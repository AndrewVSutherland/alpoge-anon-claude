#!/usr/bin/env python3
"""Global layout for all projects: every module path of the readable edition (union over the projects) gets a new path
Root.Area.Group.File (or Root.Area.File when the area is small), where areas and groups are communities of the union
import graph (Louvain modularity; edges: direct imports, files imported together by the same file, files importing the
same file, the last two weighted down by how many files share the neighbour). Areas are split recursively into groups
of at most MAX files; groups smaller than MIN are merged into their best-connected sibling. Statements/ and Main*
keep their paths. Writes <out>/layout.json: {"areas": {aid: {"groups": {gid: [modules]}, "files": [modules]}},
per root}, and <out>/briefs/<aid>.md, the material for naming: per group, its files and their main declarations.
usage: cluster_all.py <readable root (…/readable/readable)> <out dir>"""
import sys, os, re, json, random
from collections import defaultdict
sys.setrecursionlimit(100000)
RD, OUT = sys.argv[1:3]; MAX, MIN, AREA_MAX = 100, 20, 2500
IMP = re.compile(r'^\s*(?:public\s+|meta\s+|private\s+)*import\s+(?:all\s+)?(\S+)', re.M)
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)*(theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+([^\s:({\[]+)', re.M)
DOC = re.compile(r'/--\s*(.*?)(?:-/|\n\n)', re.S)
imports, text_of = defaultdict(set), {}
for p in sorted(os.listdir(RD)):
    src = os.path.join(RD, p, 'src')
    for d, _, fs in os.walk(src):
        for f in fs:
            if not f.endswith('.lean'): continue
            q = os.path.join(d, f); m = os.path.relpath(q, src)[:-5].replace(os.sep, '.')
            t = open(q, encoding='utf-8').read()
            imports[m] |= set(IMP.findall(t)); text_of.setdefault(m, t)
mods = set(imports)
imports = {m: {x for x in v if x in mods and x != m} for m, v in imports.items()}
importers = defaultdict(set)
for m, xs in imports.items():
    for x in xs: importers[x].add(m)
ADJ = defaultdict(lambda: defaultdict(float))
def link(ms, wt):
    ms = sorted(ms)
    if len(ms) < 2 or len(ms) > 300: return
    w = wt / (len(ms) - 1)
    for i, a in enumerate(ms):
        for c in ms[i + 1:]: ADJ[a][c] += w; ADJ[c][a] += w
for m, xs in imports.items():
    for x in xs: ADJ[m][x] += 1; ADJ[x][m] += 1
    link(xs, 1.0)
for x, ms in importers.items(): link(ms, 0.5)

def louvain(nodes, seed=0):
    nodes = set(nodes); rnd = random.Random(seed)
    W = {n: {v: w for v, w in ADJ[n].items() if v in nodes} for n in nodes}
    members = {n: {n} for n in nodes}
    while True:
        m2 = sum(sum(w.values()) for w in W.values())
        if m2 == 0: break
        deg = {n: sum(W[n].values()) for n in W}; c_of = {n: n for n in W}; tot = dict(deg)
        moved = anymove = True; anymove = False; order = sorted(W)
        while moved:
            moved = False; rnd.shuffle(order)
            for n in order:
                cn = c_of[n]; tot[cn] -= deg[n]; links = defaultdict(float)
                for v, w in W[n].items():
                    if v != n: links[c_of[v]] += w
                best, bg = cn, links.get(cn, 0) - tot[cn] * deg[n] / m2
                for c, l in links.items():
                    g = l - tot[c] * deg[n] / m2
                    if g > bg + 1e-12: best, bg = c, g
                c_of[n] = best; tot[best] += deg[n]
                if best != cn: moved = anymove = True
        if not anymove: break
        groups = defaultdict(set)
        for n, c in c_of.items(): groups[c] |= members[n]
        nw = defaultdict(lambda: defaultdict(float))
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
        where = {m: i for i, q in enumerate(parts) for m in q}; links = defaultdict(float)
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

layout = {}
for root in ['P', 'Q', 'R']:
    files = {m for m in mods if m.split('.')[0] == root}
    areas = merge_small(louvain(files), files, 150) if len(files) > MAX else [files]
    final = []
    for a in areas: final += split(a, AREA_MAX, 150) if len(a) > AREA_MAX else [a]
    R = {}
    for i, a in enumerate(sorted(final, key=lambda a: -len(a))):
        aid = f'{root}{i:03d}'
        if len(a) <= MAX: R[aid] = {'files': sorted(a), 'groups': {}}
        else: R[aid] = {'files': [], 'groups': {f'{aid}g{j:02d}': sorted(g) for j, g in enumerate(sorted(split(a, MAX, MIN), key=lambda g: -len(g)))}}
    layout[root] = R
    print(root, len(files), 'files,', len(R), 'areas, sizes', sorted((len(v['files']) + sum(map(len, v['groups'].values())) for v in R.values()), reverse=True)[:25], file=sys.stderr)
os.makedirs(os.path.join(OUT, 'briefs'), exist_ok=True)
json.dump(layout, open(os.path.join(OUT, 'layout.json'), 'w'), indent=0)

def summary(m):
    t = text_of[m]; ds = [n for _, n in DECL.findall(t)]
    doc = DOC.search(t); doc = re.sub(r'\s+', ' ', doc.group(1))[:110] if doc else ''
    return f"- `{m.split('.')[-1]}` (was {'.'.join(m.split('.')[:-1])}): {', '.join(ds[:6])}{' …' if len(ds) > 6 else ''}" + (f" — {doc}" if doc else '')
def top(g, k=10):
    gs = set(g)
    return sorted(g, key=lambda m: (-len(importers[m] & gs), -len(DECL.findall(text_of[m])), m))[:k]
for root, R in layout.items():
    for aid, a in R.items():
        with open(os.path.join(OUT, 'briefs', aid + '.md'), 'w') as f:
            n = len(a['files']) + sum(map(len, a['groups'].values()))
            f.write(f'# Area {aid} ({n} files, root {root})\n')
            if a['files']:
                f.write(f'\n(no groups: the area is small; its {len(a["files"])} files sit directly in it; the most central:)\n')
                for m in top(a['files'], 15): f.write(summary(m) + '\n')
            for gid, g in a['groups'].items():
                f.write(f'\n## Group {gid} ({len(g)} files; the {min(10, len(g))} most central:)\n')
                for m in top(g): f.write(summary(m) + '\n')
print('total groups', sum(len(a['groups']) or 1 for R in layout.values() for a in R.values()), file=sys.stderr)
