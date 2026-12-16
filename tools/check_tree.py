#!/usr/bin/env python3
"""Check that projects/ is exactly the release, renamed (the edition's renaming), relaid out (names/directory-layout.tsv),
plus edits: render every Lean file of every released project and compare it with the repository's copy. Writes the
differences as a unified patch (release rendered -> repository), and reports any file present on one side only.
usage: check_tree.py <release dir (project-*/ extracted)> <names dir> <projects dir> <patch out>"""
import sys, os, re, difflib
from collections import defaultdict
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'edition'))
REL, NAMES, PROJ, OUT = sys.argv[1:5]
from readable import Edition
lay = dict(l.rstrip('\n').split('\t') for l in list(open(f'{NAMES}/directory-layout.tsv', encoding='utf-8'))[1:])
pmap = dict(l.rstrip('\n').split('\t') for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'projects.tsv')))
IMP = re.compile(r'^(\s*(?:public\s+|meta\s+|private\s+)*import\s+(?:all\s+)?)(\S+)', re.M)
MODTOK = re.compile(r"(?<![A-Za-z0-9_'.])[PQR](?:\.[A-Z][A-Za-z0-9_']*)+(?![A-Za-z0-9_'.])")
def relay(t):
    t = IMP.sub(lambda m: m.group(1) + lay.get(m.group(2), m.group(2)), t)
    return MODTOK.sub(lambda m: lay.get(m.group(0), m.group(0)), t)
diffs, only_rel, same, total = [], [], 0, 0
for proj, d in sorted(pmap.items()):
    ed = Edition(NAMES, proj); src = os.path.join(REL, proj, 'src'); seen = set()
    for root, _, fs in os.walk(src):
        for f in fs:
            if not f.endswith('.lean'): continue
            rel = os.path.relpath(os.path.join(root, f), src)[:-5]; mod = rel.replace(os.sep, '.')
            nm = ed.module(mod); nm = lay.get(nm, nm)
            path = os.path.join(PROJ, d, 'src', *nm.split('.')) + '.lean'; seen.add(os.path.normpath(path))
            want = relay(ed.file(mod, open(os.path.join(src, rel + '.lean'), encoding='utf-8', newline='').read())[0])
            total += 1
            if not os.path.exists(path): only_rel.append(path); continue
            have = open(path, encoding='utf-8', newline='').read()
            if have == want: same += 1; continue
            rp = os.path.relpath(path, os.path.dirname(os.path.abspath(PROJ)))
            diffs.append((rp, ''.join(difflib.unified_diff(want.splitlines(True), have.splitlines(True), 'a/' + rp, 'b/' + rp))))
    extra = [os.path.join(r, f) for r, _, fs in os.walk(os.path.join(PROJ, d, 'src')) for f in fs
             if f.endswith('.lean') and os.path.normpath(os.path.join(r, f)) not in seen]
    if extra: print(proj, 'files only in the repository:', extra[:5], file=sys.stderr); only_rel += ['+' + e for e in extra]
with open(OUT, 'w', encoding='utf-8') as f:
    for _, d in sorted(diffs): f.write(d)
print(f'{total} released Lean files: {same} identical after renaming and layout, {len(diffs)} edited, {len(only_rel)} missing or extra')
for p, _ in sorted(diffs): print('  edited:', p)
sys.exit(1 if only_rel else 0)
