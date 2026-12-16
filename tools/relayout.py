#!/usr/bin/env python3
"""Apply the clustered layout to projects/: every module Root.Topic.File of the readable edition moves to
Root.Area.Group.File (or Root.Area.File), the same new path in every project, and every import line in every file
(Statements and Main included) is rewritten accordingly. Area and group names come from the naming TSVs
(id <TAB> Name); a name used twice in the same directory gets a numeric suffix, as does a file name.
Writes <layout dir>/modules.tsv: edition module <TAB> new module (all modules that move).
usage: relayout.py <layout dir> <projects dir>"""
import sys, os, re, json, glob, shutil
from collections import defaultdict
LD, PD = sys.argv[1:3]
layout = json.load(open(os.path.join(LD, 'layout.json')))
names = {}
for f in sorted(glob.glob(os.path.join(LD, 'names-*.tsv'))):
    for l in open(f, encoding='utf-8'):
        l = l.rstrip('\n')
        if not l.strip() or '\t' not in l: continue
        k, v = l.split('\t', 1); v = re.sub(r'[^A-Za-z]', '', v.strip())
        if v and v[0].isupper(): names[k.strip()] = v
def uniq(name, used):
    n, k = name, 1
    while n.lower() in used: k += 1; n = f'{name}{k}'
    used.add(n.lower()); return n
newmod = {}; missing = []
for root, areas in layout.items():
    used_a = set()
    for aid, a in areas.items():
        if aid not in names: missing.append(aid)
        an = uniq(names.get(aid, f'Area{aid[1:]}'), used_a)
        def place(mods, prefix):
            used_f = set()
            for m in sorted(mods, key=lambda m: m.split('.')[-1]):
                newmod[m] = f'{prefix}.{uniq(m.split(".")[-1], used_f)}'
        if a['files']: place(a['files'], f'{root}.{an}')
        used_g = {an.lower()}
        for gid, g in a['groups'].items():
            if gid not in names: missing.append(gid)
            gn = uniq(names.get(gid, f'Group{gid.split("g")[-1]}'), used_g)
            place(g, f'{root}.{an}.{gn}')
if missing: print('WARNING: no name for', len(missing), 'ids, e.g.', missing[:5], file=sys.stderr)
assert len(set(newmod.values())) == len(newmod), 'new module paths collide'
with open(os.path.join(LD, 'modules.tsv'), 'w') as f:
    f.write('edition\tnew\n')
    for m in sorted(newmod): f.write(f'{m}\t{newmod[m]}\n')
IMP = re.compile(r'^(\s*(?:public\s+|meta\s+|private\s+)*import\s+(?:all\s+)?)(\S+)', re.M)
MODTOK = re.compile(r"(?<![A-Za-z0-9_'.])[PQR](?:\.[A-Z][A-Za-z0-9_']*)+(?![A-Za-z0-9_'.])")
for proj in sorted(os.listdir(PD)):
    src = os.path.join(PD, proj, 'src'); moved = 0; rew = 0
    files = []
    for d, _, fs in os.walk(src):
        for fn in fs:
            if fn.endswith('.lean'): files.append(os.path.relpath(os.path.join(d, fn), src))
    texts = {}
    for rel in files:
        t = open(os.path.join(src, rel), encoding='utf-8', newline='').read()
        t2 = IMP.sub(lambda m: m.group(1) + newmod.get(m.group(2), m.group(2)), t)
        # module names elsewhere: `open private ... from <Module>`
        t2 = MODTOK.sub(lambda m: newmod.get(m.group(0), m.group(0)), t2)
        rew += t2 != t; texts[rel] = t2
    for rel in files: os.remove(os.path.join(src, rel))
    for rel, t in texts.items():
        m = rel[:-5].replace(os.sep, '.')
        nm = newmod.get(m, m); moved += nm != m
        p = os.path.join(src, *nm.split('.')) + '.lean'
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, 'w', encoding='utf-8', newline='') as f: f.write(t)
    for d, ds, fs in sorted(os.walk(src, topdown=False)):
        if not os.listdir(d): os.rmdir(d)
    print(f'{proj}: {len(files)} files, {moved} moved, {rew} with imports rewritten')
