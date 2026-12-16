#!/usr/bin/env python3
"""Where every declaration is used, across all the proofs: data for the "used by" lists of the explorer and for the
atlas (atlas.html), the map of the whole repository.

usage: build_usage.py DATA        (DATA = explorer/data, with views.json and views/<id>/graph.json.gz already built)

Reads, for each view (one per proof file), which declarations of which files the proof uses (its `used` flags) and
which files it imports.  A declaration is identified across the proofs by its file path and its name; a file path
can hold different versions of the file in different projects (identified by the hash of the text), and the data
record which proofs have which version.

Writes
  DATA/usage/<directory>.json.gz   one per directory of files:
      {"files": {<file name>: {"imp": MASK, "use": MASK, "ver": {<hash>: MASK} (only when the proofs have more
                                than one version), "decls": {<declaration name>: MASK}}}}
      MASK: the set of views, as a hexadecimal number whose bit k stands for views.json[k];
      "imp": the views that import the file, "use": those that use at least one declaration in it;
      "decls" lists every declaration that some view uses.
  DATA/atlas.json.gz               {"views": [...], "files": [[path, lines, imp, use, ndecls, nused, nversions], ...]}
                                   (ndecls: declarations in the file; nused: declarations some view uses)
  DATA/atlas-names.json.gz         {"ns": [namespace, ...], "names": [[ns index, last component, file index, nviews]]}
                                   for searching every used declaration by name
"""
import gzip, json, os, sys
from collections import defaultdict

DATA = sys.argv[1]
views = json.load(open(os.path.join(DATA, 'views.json')))
assert len(views) <= 64
files = {}                                    # path -> {lines, imp, use, ver{h: mask}, decls{name: mask}, ndecls{h: n}}
for k, v in enumerate(views):
    bit = 1 << k
    g = json.load(gzip.open(os.path.join(DATA, 'views', v['id'], 'graph.json.gz')))
    F = g['files']; ndecl = defaultdict(int)
    for i in range(len(g['name'])): ndecl[g['file'][i]] += 1
    for fi, f in enumerate(F):
        r = files.setdefault(f['path'], dict(lines=0, imp=0, use=0, ver={}, decls={}, ndecls={}))
        r['imp'] |= bit; r['ver'][f['h']] = r['ver'].get(f['h'], 0) | bit
        r['lines'] = max(r['lines'], f['lines']); r['ndecls'][f['h']] = max(r['ndecls'].get(f['h'], 0), ndecl[fi])
    for i, n in enumerate(g['name']):
        if g['used'][i]:
            r = files[F[g['file'][i]]['path']]; r['use'] |= bit; r['decls'][n] = r['decls'].get(n, 0) | bit

hexm = lambda m: format(m, 'x')
shards = defaultdict(dict)
for p, r in files.items():
    d, _, b = p.rpartition('/')
    e = {'imp': hexm(r['imp']), 'use': hexm(r['use']), 'decls': {n: hexm(m) for n, m in sorted(r['decls'].items())}}
    if len(r['ver']) > 1: e['ver'] = {h: hexm(m) for h, m in sorted(r['ver'].items())}
    shards[d][b] = e
U = os.path.join(DATA, 'usage')
for d, fs in shards.items():
    out = os.path.join(U, d + '.json.gz'); os.makedirs(os.path.dirname(out), exist_ok=True)
    with gzip.GzipFile(out, 'wb', mtime=0) as z: z.write(json.dumps({'files': fs}, separators=(',', ':'), ensure_ascii=False).encode())

paths = sorted(files)
atlas = {'views': [{k: v[k] for k in ('id', 'base', 'part', 'project')} for v in views],
         'files': [[p, files[p]['lines'], hexm(files[p]['imp']), hexm(files[p]['use']), max(files[p]['ndecls'].values()),
                    len(files[p]['decls']), len(files[p]['ver'])] for p in paths]}
with gzip.GzipFile(os.path.join(DATA, 'atlas.json.gz'), 'wb', mtime=0) as z: z.write(json.dumps(atlas, separators=(',', ':'), ensure_ascii=False).encode())

ns = {}; names = []
for fi, p in enumerate(paths):
    for n, m in sorted(files[p]['decls'].items()):
        a, _, b = n.rpartition('.')
        names.append([ns.setdefault(a, len(ns)), b, fi, bin(m).count('1')])
with gzip.GzipFile(os.path.join(DATA, 'atlas-names.json.gz'), 'wb', mtime=0) as z:
    z.write(json.dumps({'ns': list(ns), 'names': names}, separators=(',', ':'), ensure_ascii=False).encode())
print(f'{len(views)} views, {len(files)} file paths ({sum(len(r["ver"]) > 1 for r in files.values())} with several versions), '
      f'{len(names)} used declarations, {len(shards)} usage shards')
