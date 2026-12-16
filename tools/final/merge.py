"""Merge the readers' proposals (out/*.tsv) with the layers so far into one name map, and check it.
Writes data/map-all.pkl (pre, word) and data/names-all.tsv (every qualified rename with source and reason)."""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool')
from common import *
from layers import renamer
L = pickle.load(open(WORK+'/data/layers.pkl', 'rb')); word = dict(L['word']); pre = dict(L['pre'])
code2word, ev = load_ids(); M = load_master()
X = pickle.load(open(WORK+'/data/extns.pkl', 'rb'))
rev = {r['current_qualified_name']: r for r in csv.DictReader(open(WORK+'/data/reviewer-217.csv', newline=''))}
reason = {k: rev[k]['reason'] for k in rev}
KEYWORDS = set('end at from fun open in with do then else if let have show by match where deriving instance structure class def theorem lemma example namespace section variable universe import export private protected noncomputable partial unsafe mutual Type Sort Prop this default macro notation syntax for return calc local scoped attribute set_option abbrev inductive axiom opaque using suffices obtain nomatch nofun forall exists'.split())
stats = collections.Counter(); issues = []
meta = {}; kept = {}
# namespaces that the cited-name results tie to published namespaces
g4ns = pickle.load(open(WORK+'/data/g4-ns.pkl', 'rb')) if os.path.exists(WORK+'/data/g4-ns.pkl') else {}
for k, w in g4ns.items():
    if k not in pre: pre[k] = (w, 'published'); reason[k] = 'Its declarations are the internal counterparts of the published namespace of that name.'; stats['published namespace'] += 1
for f in sorted(glob.glob(WORK + '/out/g[1-4]*.tsv')):
    pid = os.path.basename(f)[:-4]
    keys = [l.strip() for l in open(f'{WORK}/packets/{pid}.keys') if l.strip()]
    rows = list(csv.DictReader(open(f, encoding='utf-8'), delimiter='\t', quoting=csv.QUOTE_NONE))
    got = {r['key'] for r in rows}
    miss = [k for k in keys if k not in got]
    if miss: issues.append((pid, 'missing keys', len(miss), miss[:3]))
    for r in rows:
        k = r['key']; new = (r.get('new_name') or '').strip(); kind, _, name = k.partition(':')
        if not new: issues.append((pid, 'empty name', k)); continue
        if kind not in ('decl', 'field', 'ns'): issues.append((pid, 'bad key', k)); continue
        if not re.match(r"^[A-Za-z_][A-Za-z0-9_']*$", new): issues.append((pid, 'not an identifier', k, new)); continue
        if new in KEYWORDS: issues.append((pid, 'keyword', k, new)); continue
        w = name.rpartition('.')[2]
        if w not in ev: stats['skipped: current word is plain'] += 1; issues.append((pid, 'plain word, kept', k, new)); continue
        if kind == 'decl' and name not in M: issues.append((pid, 'unknown declaration', k)); continue
        if new == w and name not in pre: stats['kept current name'] += 1; meta[name] = (kind, r.get('confidence', ''), r.get('reason', '')); kept[name] = r.get('reason', ''); continue
        if name in pre and pre[name][0] != new:
            src = pre[name][1]
            issues.append((pid, f'differs from {src}', k, pre[name][0] + ' vs ' + new))
            stats['conflict with ' + src] += 1
            continue
        if name in pre: stats['same as layer'] += 1
        pre[name] = (new, pid); meta[name] = (kind, r.get('confidence', ''), r.get('reason', ''))
        reason[name] = r.get('reason', '')
        stats[kind + ' ' + r.get('confidence', '?')] += 1
# manual decisions (data/reconcile.tsv: key<TAB>new_name<TAB>note), applied last
rp = WORK + '/data/reconcile.tsv'
if os.path.exists(rp):
    for r in csv.DictReader(open(rp, encoding='utf-8'), delimiter='\t', quoting=csv.QUOTE_NONE):
        name = r['key'].partition(':')[2]
        if r['new_name'] == '-':
            if name in pre: del pre[name]; stats['reconcile: dropped'] += 1
            continue
        pre[name] = (r['new_name'], 'reconciled'); stats['reconcile'] += 1
        if r.get('note'): reason[name] = r['note']
        km = meta.get(name)
        meta[name] = (r['key'].partition(':')[0], 'high', r.get('note') or (km[2] if km else reason.get(name, '')))
# names changed by the pass over the entries the second check commented on (data/name-pass.tsv)
npf = WORK + '/data/name-pass.tsv'
if os.path.exists(npf):
    for r in csv.DictReader(open(npf, encoding='utf-8'), delimiter='\t', quoting=csv.QUOTE_NONE):
        kind_, _, name = r['key'].partition(':')
        if name in pre and pre[name][1] in ('published', 'reviewer', 'reconciled'): issues.append(('name-pass', 'settled name, not changed', name)); continue
        km = meta.get(name)
        pre[name] = (r['new_name'], 'second check'); stats['second check'] += 1
        meta[name] = (kind_, r.get('confidence') or 'medium', (km[2] if km else reason.get(name, '')))
# the second external review and the theorems outside the 41 (data/review2-names.tsv, written by review2.py)
r2f = WORK + '/data/review2-names.tsv'
if os.path.exists(r2f):
    for r in csv.DictReader(open(r2f, encoding='utf-8'), delimiter='\t', quoting=csv.QUOTE_NONE):
        kind_, _, name = r['key'].partition(':')
        if name in pre and pre[name][1] == 'published' and pre[name][0] != r['new_name']: issues.append(('review2', 'published name, not changed', name)); continue
        src_ = 'beyond41' if r['source'].startswith('b41') else 'review2'
        km = meta.get(name)
        pre[name] = (r['new_name'], src_); stats[src_] += 1
        meta[name] = (kind_, r.get('confidence') or 'medium', (km[2] if km else reason.get(name, '')))
# a declaration with the same release code and the same text as a named one gets the same word
from parallel import find as find_parallel
def add_parallel(tag):
    par, pconf = find_parallel(pre, M)
    for x, k, w, tier in par:
        if x.rpartition('.')[2] not in ev: continue          # a plain word stays
        if tier == 'same':
            pre[x] = (w, 'parallel'); reason[x] = 'Same word in the release as `' + k + '`, and the same statement once every reference is resolved.'
        else:
            pre[x] = (w, 'parallel-def'); reason[x] = 'Parallel definition: the same word in the release and the same text as `' + k + '`, but built on different local definitions, so the two need not agree.'
        parallel_of[x] = k; stats['same code, ' + tier + ' ' + tag] += 1
    for c in pconf: issues.append(('parallel', 'named differently', c))
parallel_of = {}
add_parallel('(first pass)')
# the copy of the framework used by the Zilber-Pink proofs gets the names of the original
COPY = 'ArithmeticProofFramework.subgroupInProof.'
names_all = set(M)
for pr in PD:
    p = f'{WORK}/data/index-{pr}.pkl'
    if os.path.exists(p): names_all |= pickle.load(open(p, 'rb'))[0]
prefixes = set(); prefixes_all = set()
for n in names_all:
    ps0 = n.split('.')
    for i in range(1, len(ps0)): prefixes_all.add('.'.join(ps0[:i]))
for n in names_all:
    if n.startswith(COPY):
        ps = n.split('.')
        for i in range(3, len(ps) + 1): prefixes.add('.'.join(ps[:i]))
for c in sorted(prefixes):
    o = c[len(COPY):]
    if o in pre:
        if c in pre and pre[c][0] != pre[o][0]: stats['copy: reader name replaced by the original\'s'] += 1
        if c not in pre or pre[c][0] != pre[o][0]: pre[c] = (pre[o][0], 'copy of ' + pre[o][1]); reason[c] = reason.get(o, ''); stats['copied to the Zilber-Pink copy'] += 1
    elif c in pre and o in names_all | prefixes_all:
        del pre[c]; stats['copy: reader name dropped, original unchanged'] += 1
# ---- published words: only where the published statements declare a name at the corresponding position
PP = pickle.load(open(WORK + '/data/pubpaths.pkl', 'rb'))['paths']
pubw = collections.defaultdict(collections.Counter)
for k, (w_, s_) in pre.items():
    r_ = reason.get(k, '')
    if s_ == 'published' or (s_.startswith('g4') and ('counterpart of published' in r_ or 'Published field' in r_)):
        cw = k.rpartition('.')[2]
        if cw in ev: pubw[cw][w_] += 1
allw = dict(word)
for cw, c in pubw.items():
    if len(c) == 1 and cw not in allw: allw[cw] = next(iter(c))
cache = {}
def parts_(name):
    if name in cache: return cache[name]
    ps = name.split('.'); par = parts_('.'.join(ps[:-1])) if len(ps) > 1 else []
    w_ = ps[-1]
    if name in pre: nw = pre[name][0]
    elif w_ in allw and '.'.join(par + [allw[w_]]) in PP: nw = allw[w_]; add[name] = nw
    else: nw = w_
    cache[name] = par + [nw]; return cache[name]
add = {}
for n in sorted(names_all | prefixes_all): parts_(n)
for n, nw in add.items():
    pre[n] = (nw, 'published'); reason[n] = 'The published statements declare this name at the corresponding position.'; stats['published, by position'] += 1
add_parallel('(after published names)')
pickle.dump(parallel_of, open(WORK + '/data/parallel-of.pkl', 'wb'))
word = {}       # a published word is no longer applied to every declaration that shares its code
print('merged:', dict(stats))
# ---- checks
new = renamer(word, pre)
img = collections.defaultdict(list)
for n in M: img[new(n)].append(n)
col = {k: v for k, v in img.items() if len(v) > 1}
print('declaration collisions:', len(col))
for k, v in list(col.items())[:20]: print('   ', k, '<=', v)
# fields vs siblings: need constants of each project
allc = set()
for pr in PD:
    p = f'{WORK}/data/index-{pr}.pkl'
    if os.path.exists(p): allc |= pickle.load(open(p, 'rb'))[0]
if allc:
    img2 = collections.defaultdict(set)
    for n in allc: img2[new(n)].add(n)
    col2 = {k: v for k, v in img2.items() if len(v) > 1}
    print('collisions among all constants incl. fields (projects indexed so far):', len(col2))
    for k, v in list(col2.items())[:20]: print('   ', k, '<=', sorted(v))
# namespaces or structures whose new word equals an external root namespace or an opened external namespace
extroot = {n.split('.')[0] for n in X['ns']} | {n.split('.')[0] for n in X['names']}
bad = [(k, v[0]) for k, v in pre.items() if v[0] in extroot and (k not in M or M[k]['kind'] in ('structure', 'class', 'inductive')) and k.rpartition('.')[2] != v[0]]
print('new namespace or type names equal to a Mathlib root name:', len(bad))
for b in bad[:40]: print('   ', b)
for i in issues[:60]: print('  issue:', i)
print('issues:', len(issues))
with open(WORK + '/data/names-all.tsv', 'w', encoding='utf-8') as f:
    f.write('kind\tcurrent_qualified\tnew_word\tsource\tconfidence\treason\n')
    for k, (w, s) in sorted(pre.items()):
        kind, conf, rs = meta.get(k, ('decl' if k in M else 'ns', '', reason.get(k, 'equal to the published definition of that name' if s == 'published' else '')))
        f.write(f'{kind}\t{k}\t{w}\t{s}\t{conf}\t{rs}\n')
pickle.dump(dict(pre=pre, word=word, kept=kept, reason=reason), open(WORK + '/data/map-all.pkl', 'wb'))
print('qualified entries:', len(pre))
