"""Directory names for the shared framework from out/g5-*.tsv -> data/layout-names.json; then layout2.py and the
per-project module maps: data/map-final.pkl = map-all.pkl + modmap {project: {current module: new module}}"""
import sys, subprocess; sys.path.insert(0, '/home/claude/grh/levent/rename/tool')
from common import *
areas, groups, why = {}, {}, {}
for f in sorted(glob.glob(WORK + '/out/g5-*.tsv')):
    for r in csv.DictReader(open(f, encoding='utf-8'), delimiter='\t', quoting=csv.QUOTE_NONE):
        kind, _, i = r['key'].partition(':')
        assert re.match(r'^[A-Z][A-Za-z0-9]*$', r['new_name']), r
        (areas if kind == 'area' else groups)[i] = r['new_name']; why[r['key']] = (r['confidence'], r['reason'])
L2 = pickle.load(open(WORK + '/data/layout2.pkl', 'rb'))
miss = [a for a in L2['core'] if a not in areas] + [g for a in L2['core'].values() for g in a if g not in groups]
print('areas named:', len(areas), 'groups named:', len(groups), 'missing:', miss)
if miss: sys.exit(1)
assert len(set(areas.values())) == len(areas), 'area names not distinct'
for a, gs in L2['core'].items():
    ns = [groups[g] for g in gs]; assert len(set(n.lower() for n in ns)) == len(ns), (a, ns)
existing = {d[1] for d in L2['dir_of'].values() if len(d) > 1 and d[0] in ('P', 'Q', 'R') and d[1] != 'Framework'}
print('area names that also exist outside the framework:', sorted(set(areas.values()) & existing))
json.dump(dict(core='Framework', areas=areas, groups=groups, why={k: list(v) for k, v in why.items()}), open(WORK + '/data/layout-names.json', 'w'), indent=1)
subprocess.run([sys.executable, WORK + '/tool/layout2.py', WORK + '/data/layout-names.json'], check=True)
L2 = pickle.load(open(WORK + '/data/layout2.pkl', 'rb')); T = pickle.load(open(WORK + '/data/modtable.pkl', 'rb'))['tab']
# ---- directories outside the framework: names from out/g6-*.tsv (and data/dir-reconcile.tsv, applied last)
dirs = {}; dwhy = {}
for f in sorted(glob.glob(WORK + '/out/g6-*.tsv')) + [WORK + '/data/dir-reconcile.tsv']:
    if not os.path.exists(f): continue
    for r in csv.DictReader(open(f, encoding='utf-8'), delimiter='\t', quoting=csv.QUOTE_NONE):
        kind, _, i = r['key'].partition(':')
        assert re.match(r'^[A-Z][A-Za-z0-9]*$', r['new_name']), r
        dirs[tuple(i.split('/'))] = r['new_name']
        dwhy[r['key']] = (r.get('confidence') or 'low', r.get('reason') or r.get('note') or '')
# a directory that was named after a namespace follows that namespace when the name pass renames it
if os.path.exists(WORK + '/data/name-pass.tsv'):
    ren = {}
    for r in csv.DictReader(open(WORK + '/data/name-pass.tsv', encoding='utf-8'), delimiter='\t', quoting=csv.QUOTE_NONE):
        if r['key'].startswith('ns:') and r.get('was'): ren.setdefault(r['was'], set()).add(r['new_name'])
    ren = {k: next(iter(v)) for k, v in ren.items() if len(v) == 1}
    synced = []
    for k, v in list(dirs.items()):
        if v in ren and ren[v] != v and k[-1] != v:          # not where the reader kept the directory's own name
            sibs = {dirs[k2] for k2 in dirs if k2[:-1] == k[:-1] and k2 != k}
            if ren[v] in sibs: continue
            dirs[k] = ren[v]; synced.append(('/'.join(k), v, ren[v]))
    print('directories renamed with their namespace:', len(synced)); [print('   ', x) for x in synced]
    json.dump(synced, open(WORK + '/data/dir-synced.json', 'w'))
def newdir(q):
    """q: components of a dotted module path outside the framework -> the same with area and group renamed"""
    if len(q) < 3 or q[1] == 'Framework': return q
    a = dirs.get((q[0], q[1]), q[1])
    if len(q) > 3: return [q[0], a, dirs.get((q[0], q[1], q[2]), q[2])] + q[3:]
    return [q[0], a] + q[2:]
an = collections.defaultdict(set)
for o, p_ in L2['path'].items():
    q = p_.split('.'); n = newdir(q); L2['path'][o] = '.'.join(n); L2['dir_of'][o] = tuple(n[:-1])
    if len(n) > 2: an[n[1].lower()].add((q[0], q[1]) if q[1] != 'Framework' else ('P', 'Framework'))
dup = {k: v for k, v in an.items() if len(v) > 1}
assert not dup, ('area names not distinct', dup)
gdup = collections.defaultdict(set)
for o, p_ in L2['path'].items():
    q = p_.split('.')
    if len(q) > 3: gdup[(q[0], q[1], q[2].lower())].add(q[2])
assert all(len(v) == 1 for v in gdup.values())
# single files placed by hand (data/path-overrides.tsv: original module, new dotted path), applied last
pov = WORK + '/data/path-overrides.tsv'; moved_by_hand = []
if os.path.exists(pov):
    for r in csv.DictReader(open(pov, encoding='utf-8'), delimiter='\t', quoting=csv.QUOTE_NONE):
        o = r['original_module']; assert o in L2['path'], o
        assert re.match(r'^[PQR](\.[A-Z][A-Za-z0-9]*)+$', r['new_path']), r
        moved_by_hand.append((o, L2['path'][o], r['new_path'])); L2['path'][o] = r['new_path']; L2['dir_of'][o] = tuple(r['new_path'].split('.')[:-1])
    c = collections.Counter(p_.lower() for p_ in L2['path'].values()); assert all(v == 1 for v in c.values()), [k for k, v in c.items() if v > 1][:5]
    print('files placed by hand:', len(moved_by_hand))
pickle.dump(L2, open(WORK + '/data/layout2.pkl', 'wb'))
LN = json.load(open(WORK + '/data/layout-names.json')); LN['dirs'] = {'/'.join(k): v for k, v in dirs.items()}
LN['dwhy'] = {k: list(v) for k, v in dwhy.items()}; json.dump(LN, open(WORK + '/data/layout-names.json', 'w'), indent=1)
print('directories outside the framework named:', len(dirs))
modmap = collections.defaultdict(dict)
# files that no proof builds keep their place; only their directories take the new names
for pr in PD:
    src = f'{SRC}/projects/{PD[pr]}/src'; built = {t['paths'][pr] for t in T.values() if pr in t['paths']}
    for f in glob.glob(src + '/**/*.lean', recursive=True):
        m = os.path.relpath(f, src)[:-5].replace('/', '.')
        if m in built or m.split('.')[0] not in ('P', 'Q', 'R'): continue
        n = '.'.join(newdir(m.split('.')))
        if n != m: modmap[pr][m] = n
print('files no proof builds, moved with their directories:', {p: len(m) for p, m in sorted(modmap.items()) if m})
for o, t in T.items():
    for pr, cur in t['paths'].items():
        if cur != L2['path'][o]: modmap[pr][cur] = L2['path'][o]
mp_ = pickle.load(open(WORK + '/data/map-all.pkl', 'rb')); mp_['modmap'] = dict(modmap)
pickle.dump(mp_, open(WORK + '/data/map-final.pkl', 'wb'))
print('modules moved or renamed, per project:', {p: len(m) for p, m in sorted(modmap.items())})
# every project: new paths distinct
for pr in PD:
    src = f'{SRC}/projects/{PD[pr]}/src'
    allm = [os.path.relpath(f, src)[:-5].replace('/', '.') for f in glob.glob(src + '/**/*.lean', recursive=True)]
    news = [modmap[pr].get(m, m) for m in allm]
    c = collections.Counter(n.lower() for n in news)
    assert len(c) == len(news), (pr, [k for k, v in c.items() if v > 1][:5])
print('paths distinct in every project (also ignoring case)')
