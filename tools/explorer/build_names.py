#!/usr/bin/env python3
"""The names chosen in the final renaming, for the explorer's inspector: what each is based on and its description.

usage: build_names.py NAMES DATA      (NAMES = the repository's names/, DATA = explorer/data)

Reads NAMES/renames.tsv and writes DATA/names.json.gz:
  {"d":  {qualified name: [kind, basis, description]}      declarations
   "ns": {namespace: [basis, description]}
   "f":  {structure: [[field or constructor, description], ...]}}
The descriptions are editorial summaries, not the authors'; they are shown next to the name and are not in the Lean files."""
import csv, gzip, json, os, sys
NAMES, DATA = sys.argv[1], sys.argv[2]
d, ns, f = {}, {}, {}
for r in csv.DictReader(open(os.path.join(NAMES, 'renames.tsv'), encoding='utf-8'), delimiter='\t'):
    q, k = r['qualified_name'], r['kind']
    if k == 'namespace': ns[q] = [r['basis'], r['description']]
    elif k in ('field', 'constructor'): f.setdefault(q.rpartition('.')[0], []).append([q.rpartition('.')[2], r['description']])
    else: d[q] = [k, r['basis'], r['description']]
with gzip.open(os.path.join(DATA, 'names.json.gz'), 'wt', encoding='utf-8', compresslevel=9) as o:
    json.dump({'d': d, 'ns': ns, 'f': f}, o, ensure_ascii=False, separators=(',', ':'))
print(f'{len(d)} declarations, {len(ns)} namespaces, {sum(map(len, f.values()))} fields and constructors of {len(f)} structures; '
      f'{os.path.getsize(os.path.join(DATA, "names.json.gz")) // 1024} KB')
