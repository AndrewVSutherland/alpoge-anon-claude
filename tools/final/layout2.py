"""New directory layout, keyed by original module so that a module has one path in every project.

- Modules of root P that every one of the 56 proofs uses (the shared core) are clustered afresh by their
  import graph into areas and groups and go under P/<CORE>/<Area>/<Group>/.
- Every other module keeps the area and group it has now (the one most of its project copies have).
- A file is named after its principal declaration (final name): the first of structure/class/inductive,
  definition, theorem that the most proofs use.
Writes data/layout2.pkl: {'path': {orig module: new dotted module}, 'core': {area id: {group id: [orig]}}}
usage: layout2.py [names.json]    (names.json: {"core": "Framework", "areas": {aid: name}, "groups": {gid: name}})"""
import os, sys
if os.environ.get('PYTHONHASHSEED') != '0':
    os.environ['PYTHONHASHSEED'] = '0'; os.execv(sys.executable, [sys.executable] + sys.argv)   # set order must not change the clustering
sys.path.insert(0, '/home/claude/grh/levent/rename/tool')
from common import *
import random
from rename import Namer
MAX, MIN = 99, 20
T = pickle.load(open(WORK + '/data/modtable.pkl', 'rb')); tab = T['tab']
mp_ = pickle.load(open(WORK + '/data/map-all.pkl', 'rb'))
pre = {k: (v[0] if isinstance(v, tuple) else v) for k, v in mp_['pre'].items()}
N = Namer(pre, mp_['word'])
names = json.load(open(sys.argv[1])) if len(sys.argv) > 1 else {}
CORE = names.get('core', 'Framework')
IMP = re.compile(r'^\s*(?:public\s+|meta\s+|private\s+)*import\s+(?:all\s+)?(\S+)', re.M)
# ---- import graph on original module ids
imports = collections.defaultdict(set)
cp = WORK + '/data/imports-orig.pkl'
if os.path.exists(cp): imports = pickle.load(open(cp, 'rb'))
else:
    for pr in PD:
        rev = {t['paths'][pr]: o for o, t in tab.items() if pr in t['paths']}
        for o, t in tab.items():
            if pr not in t['paths']: continue
            txt = open(src_path(pr, t['paths'][pr].replace('.', '/')), encoding='utf-8').read()
            for x in IMP.findall(txt):
                if x in rev and rev[x] != o: imports[o].add(rev[x])
    imports = dict(imports); pickle.dump(imports, open(cp, 'wb'))
core = {o for o, t in tab.items() if t['nviews'] == 56 and o.startswith('P.')}
ADJ = collections.defaultdict(lambda: collections.defaultdict(float))
importers = collections.defaultdict(set)
for m in sorted(core):
    for x in sorted(imports.get(m, ())):
        if x in core: importers[x].add(m)
def link(ms, wt):
    ms = sorted(ms)
    if len(ms) < 2 or len(ms) > 300: return
    w = wt / (len(ms) - 1)
    for i, a in enumerate(ms):
        for c in ms[i + 1:]: ADJ[a][c] += w; ADJ[c][a] += w
for m in sorted(core):
    xs = sorted(x for x in imports.get(m, ()) if x in core)
    for x in xs: ADJ[m][x] += 1; ADJ[x][m] += 1
    link(xs, 1.0)
for x in sorted(importers): link(importers[x], 0.5)
def louvain(nodes, seed=0):
    nodes = set(nodes); rnd = random.Random(seed)
    W = {n: {v: w for v, w in ADJ[n].items() if v in nodes} for n in nodes}
    members = {n: {n} for n in nodes}
    while True:
        m2 = sum(sum(w.values()) for w in W.values())
        if m2 == 0: break
        deg = {n: sum(W[n].values()) for n in W}; c_of = {n: n for n in W}; tot = dict(deg)
        moved = True; anymove = False; order = sorted(W)
        while moved:
            moved = False; rnd.shuffle(order)
            for n in order:
                cn = c_of[n]; tot[cn] -= deg[n]; links = collections.defaultdict(float)
                for v, w in W[n].items():
                    if v != n: links[c_of[v]] += w
                best, bg = cn, links.get(cn, 0) - tot[cn] * deg[n] / m2
                for c, l in links.items():
                    g = l - tot[c] * deg[n] / m2
                    if g > bg + 1e-12: best, bg = c, g
                c_of[n] = best; tot[best] += deg[n]
                if best != cn: moved = anymove = True
        if not anymove: break
        groups = collections.defaultdict(set)
        for n, c in c_of.items(): groups[c] |= members[n]
        nw = collections.defaultdict(lambda: collections.defaultdict(float))
        for n in W:
            for v, w in W[n].items(): nw[c_of[n]][c_of[v]] += w
        W = {c: dict(nw[c]) for c in groups}; members = dict(groups)
        if len(W) == 1: break
    return [set(v) for v in members.values()]
def merge_small(parts, scope, lo):
    parts = [set(p) for p in parts if p]
    while len(parts) > 1:
        small = [p for p in parts if len(p) < lo]
        if not small: break
        p = min(small, key=len); me = next(i for i, q in enumerate(parts) if q is p)
        where = {m: i for i, q in enumerate(parts) for m in q}; links = collections.defaultdict(float)
        for m in p:
            for v, w in ADJ[m].items():
                if v in scope and where.get(v, me) != me: links[where[v]] += w
        tgt = max(links, key=lambda i: (links[i], -len(parts[i]))) if links else min((i for i in range(len(parts)) if i != me), key=lambda i: len(parts[i]))
        parts[tgt] |= p; parts.pop(me)
    return parts
def split(files, hi, lo):
    if len(files) <= hi: return [files]
    parts = merge_small(louvain(files), files, lo)
    if len(parts) == 1:
        g = sorted(files); k = -(-len(g) // hi); n = -(-len(g) // k)
        return [set(g[i:i + n]) for i in range(0, len(g), n)]
    out = []
    for p in parts: out += split(p, hi, lo)
    return out
areas = merge_small(louvain(core), core, 100)
corelay = {}
for i, a in enumerate(sorted(areas, key=lambda a: (-len(a), min(a)))):
    aid = f'A{i + 1:02d}'
    corelay[aid] = {f'{aid}G{j + 1:02d}': sorted(g) for j, g in enumerate(sorted(split(a, MAX, MIN), key=lambda g: (-len(g), min(g))))}
print('core modules:', len(core), '| areas:', len(corelay), [sum(map(len, g.values())) for g in corelay.values()], '| groups:', sum(len(g) for g in corelay.values()))
# ---- directories
dir_of = {}
for aid, gs in corelay.items():
    for gid, ms in gs.items():
        for o in ms: dir_of[o] = ('P', CORE, names.get('areas', {}).get(aid, aid), names.get('groups', {}).get(gid, gid))
for o, t in tab.items():
    if o in dir_of: continue
    c = collections.Counter(tuple(p.split('.')[:-1]) for p in t['paths'].values())
    dir_of[o] = max(c.items(), key=lambda x: (x[1], x[0]))[0]
# ---- file names
def camel(w):
    parts = [p for p in re.split(r"[_']+", w) if p]
    s = ''.join(p[:1].upper() + p[1:] for p in parts)
    return re.sub(r'[^A-Za-z0-9]', '', s) or 'Module'
code2word, ev = load_ids(); M_ = load_master()
def trusted(n):
    w = n.rpartition('.')[2]
    return n in pre or w in mp_['word'] or w not in ev        # named by reading or from the statements, or the author's own word
want = {}; named = 0
for o, t in tab.items():
    p = t['principal']
    if p and trusted(p) and not N.last(p).startswith('_') and len(camel(N.last(p))) >= 3:
        nm = camel(N.last(p)); par = p.rpartition('.')[0]
        if par in M_ and len(nm) < 10: nm = camel(N.last(par)) + nm          # a short name inside a structure: say whose
        want[o] = nm; named += 1
    else:   # keep the file name most project copies have now, without its number
        c = collections.Counter(re.sub(r'\d+$', '', p_.split('.')[-1]) or p_.split('.')[-1] for p_ in t['paths'].values())
        want[o] = max(c.items(), key=lambda x: (x[1], x[0]))[0]
print('files named after their principal declaration:', named, 'of', len(tab))
bydir = collections.defaultdict(list)
for o in tab: bydir[dir_of[o]].append(o)
path = {}; renum = 0
for d, ms in bydir.items():
    used = set(); 
    # modules that every project has first, then by usage, so that the plain name goes to the main one
    for o in sorted(ms, key=lambda o: (-tab[o]['nviews'], -len(tab[o]['paths']), o)):
        base = want[o]; nm = base; k = 2
        while nm.lower() in used or nm.lower() in ('con', 'aux', 'nul', 'prn'):
            nm = f'{base}{k}'; k += 1
        if nm != base: renum += 1
        used.add(nm.lower()); path[o] = '.'.join(d + (nm,))
print('modules:', len(path), '| names that needed a number:', renum, '| distinct paths:', len(set(path.values())))
same = sum(1 for o, t in tab.items() if all(p == path[o] for p in t['paths'].values()))
print('modules whose path does not change in any project:', same)
pickle.dump(dict(path=path, core=corelay, dir_of=dir_of), open(WORK + '/data/layout2.pkl', 'wb'))
big = collections.Counter(d for d in (dir_of[o] for o in tab)); print('largest directories:', big.most_common(5), '| directories over 99:', sum(1 for c in big.values() if c > 99))
