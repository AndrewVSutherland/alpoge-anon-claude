#!/usr/bin/env python3
"""The release name of every constant and module of one project, keyed by its FINAL name, for the explorer.

Every constant of the extraction of the edited release (the v2 run, release names) is carried through the edition's
words, the first layout (private names carry their module) and the final renaming. Names that Lean generates from
other names (instances without a name, macro helpers, and whatever hangs below them) come out differently in the
final build; those are matched by position instead: same module, kind and source lines, then by parent.
The result is checked against the extraction of the final build (the v5 run): every project constant there must get
a release name, and every name-based match that has source lines must sit on the same lines in both builds.

usage: orig_names_final.py <project> > out.tsv      (lines: kind <TAB> final name <TAB> release name; report on stderr)"""
import sys, glob, json, subprocess, collections
sys.path.insert(0, '/home/claude/grh/levent/rename/tool'); sys.path.insert(0, '/home/claude/alpoge-explorer/tools')
from common import *
from run_project import build_namer
from readable import Edition
P = sys.argv[1]; L = '/home/claude/grh/levent'; NAMES = '/home/claude/alpoge-lean-readable/names'
ed = Edition(NAMES, P)
lay = dict(l.rstrip('\n').split('\t') for l in list(open(f'{NAMES}/directory-layout.tsv'))[1:])
mp = pickle.load(open(WORK + '/data/map-final.pkl', 'rb')); pre = {k: v[0] for k, v in mp['pre'].items()}
N = build_namer(P, pre, {})[0]; mm = mp['modmap'].get(P, {})
PRIV = re.compile(r'^_private\.((?:[A-Za-z0-9_]+\.)*?[A-Za-z0-9_]+)\.(\d+)\.(.*)$')
def oldmod(m): e = ed.module(m); return lay.get(e, e)
def finmod(m): o = oldmod(m); return mm.get(o, o)
def final(n, m):
    r = ed.name(n, m); x = PRIV.match(r)
    if x: return f'_private.{finmod(x.group(1)) if x.group(1) == m else mm.get(lay.get(x.group(1), x.group(1)), lay.get(x.group(1), x.group(1)))}.{x.group(2)}.{N.rename(x.group(3))}'
    return N.rename(r)
def read(pat):
    out = {}
    for x in sorted(glob.glob(pat)):
        names = None; consts = []
        for l in subprocess.run(['zstd', '-dc', x], capture_output=True, check=True).stdout.decode().splitlines():
            o = json.loads(l)
            if 'names' in o: names = o['names']
            elif 'i' in o and 'm' in o: consts.append(o)
        for c in consts: out[names[c['i']]] = (c['m'], c['k'], tuple(c['r'][i] for i in (0, 2)) if 'r' in c else None)
    return out
edited = set(subprocess.run(['python3', WORK + '/tool/edited_final.py', P], capture_output=True, text=True).stdout.split())
rel = read(f'{L}/v2/results/{P}/explore/extract*.jsonl.zst'); fin = read(f'{L}/v5/results/{P}/explore/extract*.jsonl.zst')
out = {}; mods = {}
for n, (m, k, r) in rel.items():
    mods[finmod(m)] = m
bad_pos = 0; rel_left = {}; byname = 0; badex = []; bad_kind = 0; aux_moved = 0
for n, (m, k, r) in rel.items():
    f = final(n, m)
    if f in fin:
        byname += 1; out[f] = n
        fm, fk, fr = fin[f]
        if fk != k: bad_kind += 1
        elif r is None and fr is None:
            if fm != finmod(m): aux_moved += 1          # generated on demand (equation lemmas, congruence lemmas): made in another module
        elif fm != finmod(m) or r != fr:
            bad_pos += 1; badex.append((n, f, (finmod(m), k, r), fin[f]))
    else: rel_left[n] = (finmod(m), k, r)
fin_left = {f: v for f, v in fin.items() if f not in out}
# by position: same final module, kind and lines, when exactly one on each side
ia = collections.defaultdict(list); ib = collections.defaultdict(list)
for n, v in rel_left.items():
    if v[2] is not None: ia[v].append(n)
for f, v in fin_left.items():
    if v[2] is not None: ib[v].append(f)
bypos = 0; amb = 0; pairs = {}
guessed = 0
def shape(x):
    t = x.rsplit('.', 1)[-1]
    for mk in ('___macroRules_', '___unexpand_', '___elabRules_', '___macro_', '___delab_', '___aux_'):
        if mk in t: return (mk, re.search(r'_(\d+)$', t).group(1) if re.search(r'_(\d+)$', t) else '')
    return ('', re.sub(r'[A-Za-z]+', 'a', t)[:0] + ('inst' if t.startswith('inst') else t))
for key, fs in ib.items():
    ns = ia.get(key, [])
    if len(fs) == 1 and len(ns) == 1: pairs[fs[0]] = ns[0]
    elif len(fs) == len(ns) and len(fs) > 1:
        # several generated on the same lines (a notation makes a macro and an unexpander): pair by what kind of helper each is
        sf = collections.defaultdict(list); sn = collections.defaultdict(list)
        for f in fs: sf[shape(f)].append(f)
        for n in ns: sn[shape(n)].append(n)
        if set(sf) == set(sn) and all(len(v) == 1 for v in sf.values()) and all(len(v) == 1 for v in sn.values()):
            for k_ in sf: pairs[sf[k_][0]] = sn[k_][0]
            amb += len(fs)
        else:
            for f, n in zip(sorted(fs), sorted(ns)): pairs[f] = n
            guessed += len(fs)
for f, n in pairs.items(): out[f] = n; bypos += 1; fin_left.pop(f); rel_left.pop(n)
# by parent: what hangs below a positionally matched name (its equation lemmas, matchers, proofs, projections)
def split(x):
    m = PRIV.match(x); return (f'_private.{m.group(1)}.{m.group(2)}.', m.group(3)) if m else ('', x)
def relpriv(prefix):          # the private prefix of a final name -> that of the release
    if not prefix: return ''
    m = re.match(r'^_private\.(.*)\.(\d+)\.$', prefix); return f'_private.{mods.get(m.group(1), m.group(1))}.{m.group(2)}.'
byparent = 0; fp = {split(f)[1]: split(n)[1] for f, n in pairs.items()}
for f in list(fin_left):
    pf, body = split(f); ps = body.split('.')
    for i in range(len(ps) - 1, 0, -1):
        par = '.'.join(ps[:i])
        if par in fp:
            cand = relpriv(pf) + fp[par] + '.' + '.'.join(ps[i:])
            if cand in rel_left: out[f] = cand; byparent += 1; fin_left.pop(f); rel_left.pop(cand)
            break
# what is left without source lines: one on each side in a module, of the same kind (names that embed a hash of the module)
ja = collections.defaultdict(list); jb = collections.defaultdict(list)
for n, v in rel_left.items(): ja[v].append(n)
for f, v in fin_left.items(): jb[v].append(f)
bylast = 0
for key, fs in jb.items():
    ns = ja.get(key, [])
    if len(fs) == 1 and len(ns) == 1: out[fs[0]] = ns[0]; bylast += 1; fin_left.pop(fs[0]); rel_left.pop(ns[0])
allmods = {}
for l in list(open(f'{NAMES}/final-modules.tsv', encoding='utf-8'))[1:]:
    rm, path = l.split('\t')[:2]; allmods[path[:-5].replace('/', '.')] = rm
badmod = sum(1 for fm, m in mods.items() if allmods.get(fm, fm) != m)
for (fm, m) in sorted(allmods.items()):
    if fm != m: print(f'm\t{fm}\t{m}')
for f, n in sorted(out.items()):
    if f != n: print(f'c\t{f}\t{n}')
print(f'{P}: {len(fin)} constants in the final build, {len(rel)} in the build of the release; matched by name {byname}, '
      f'by position {bypos} ({amb} of them several on the same lines, told apart by the kind of helper; {guessed} paired in name order), by parent {byparent}, as the one left in its module {bylast}; modules whose path disagrees with final-modules.tsv {badmod}; without a release name {len(fin_left)}; '
      f'release constants not found {len(rel_left)}; name matches of another kind {bad_kind}, on different lines {bad_pos} in {len({x[3][0] for x in badex})} files (edited: {sorted({x[3][0] for x in badex} & edited)}; others: {sorted({x[3][0] for x in badex} - edited)[:5]}), generated lemmas made in another module {aux_moved}; modules {len(mods)}', file=sys.stderr)
for f in sorted(fin_left)[:8]: print('   final only:', f, fin_left[f], file=sys.stderr)
for n in sorted(rel_left)[:8]: print('   release only:', n, rel_left[n], file=sys.stderr)
