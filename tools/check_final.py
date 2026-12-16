#!/usr/bin/env python3
"""Check that projects/ is exactly the release, renamed, without building anything.

Every Lean file of every released project is (1) rendered in the readable edition's words (names/identifiers.tsv and
the other tables of the edition) and placed in the first layout (names/directory-layout.tsv), as tools/check_tree.py
did for the first version of this repository; (2) replaced by its edited form if it is one of the edited files
(edits/base/, described in edits/EDITS.md; edits/edits.patch is the difference to the rendering); (3) given its final
names by applying the recorded replacements (names/occurrences/<project>.jsonl.gz: for each file its final module name
and, per line, the indentation shift and the spans replaced); and compared byte for byte with the repository's copy.

usage: check_final.py <release dir (project-*/ extracted)> <repository root>"""
import sys, os, re, json, gzip
REL, REPO = sys.argv[1:3]
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'edition'))
from readable import Edition
NAMES = os.path.join(REPO, 'names'); PROJ = os.path.join(REPO, 'projects'); BASE = os.path.join(REPO, 'edits', 'base')
lay = dict(l.rstrip('\n').split('\t') for l in list(open(f'{NAMES}/directory-layout.tsv', encoding='utf-8'))[1:])
pmap = dict(l.rstrip('\n').split('\t') for l in open(os.path.join(HERE, 'projects.tsv')))
IMP = re.compile(r'^(\s*(?:public\s+|meta\s+|private\s+)*import\s+(?:all\s+)?)(\S+)', re.M)
MODTOK = re.compile(r"(?<![A-Za-z0-9_'.])[PQR](?:\.[A-Z][A-Za-z0-9_']*)+(?![A-Za-z0-9_'.])")
def relay(t):
    t = IMP.sub(lambda m: m.group(1) + lay.get(m.group(2), m.group(2)), t)
    return MODTOK.sub(lambda m: lay.get(m.group(0), m.group(0)), t)
def apply(text, rec):
    lines = text.split('\n')
    for k, v in rec.items():
        i = int(k); line = lines[i]; out = []; p = 0
        for j in range(1, len(v), 3):
            a, n, new = v[j], v[j + 1], v[j + 2]
            out.append(line[p:a]); out.append(new); p = a + n
        out.append(line[p:]); line = ''.join(out); sh = v[0]
        lines[i] = ' ' * sh + line if sh > 0 else line[-sh:] if sh < 0 else line
    return '\n'.join(lines)
total = same = edited = 0; bad = []; extra = []
for proj, d in sorted(pmap.items()):
    ed = Edition(NAMES, proj); src = os.path.join(REL, proj, 'src'); seen = set(); occ = {}
    op = os.path.join(NAMES, 'occurrences', proj + '.jsonl.gz')
    if os.path.exists(op):
        for l in gzip.open(op, 'rt', encoding='utf-8'):
            m, n, rec = json.loads(l); occ[m] = (n, rec)
    for root, _, fs in os.walk(src):
        for f in fs:
            if not f.endswith('.lean'): continue
            rel = os.path.relpath(os.path.join(root, f), src)[:-5]; mod = rel.replace(os.sep, '.')
            nm = ed.module(mod); nm = lay.get(nm, nm)
            text = relay(ed.file(mod, open(os.path.join(src, rel + '.lean'), encoding='utf-8', newline='').read())[0])
            bp = os.path.join(BASE, d, 'src', *nm.split('.')) + '.lean'
            if os.path.exists(bp): text = open(bp, encoding='utf-8', newline='').read(); edited += 1
            new, rec = occ.get(nm, (nm, {}))
            want = apply(text, rec)
            path = os.path.join(PROJ, d, 'src', *new.split('.')) + '.lean'; seen.add(os.path.normpath(path)); total += 1
            if not os.path.exists(path): bad.append(('missing', path)); continue
            if open(path, encoding='utf-8', newline='').read() == want: same += 1
            else: bad.append(('differs', path))
    extra += [os.path.join(r, f) for r, _, fs in os.walk(os.path.join(PROJ, d, 'src')) for f in fs
              if f.endswith('.lean') and os.path.normpath(os.path.join(r, f)) not in seen]
print(f'{total} released Lean files: {same} reproduced exactly ({edited} of them from an edited file in edits/base), '
      f'{len(bad)} not reproduced, {len(extra)} files in the repository that the release does not have')
for k, p in bad[:20]: print(' ', k, p)
for p in extra[:20]: print('  extra', p)
sys.exit(1 if bad or extra else 0)
