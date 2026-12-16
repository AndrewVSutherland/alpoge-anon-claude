#!/usr/bin/env python3
"""Corrections, in files that no proof file imports (so that Lean recorded no references for them), of references the
renaming missed: a qualified name whose namespace was renamed, pointing at a declaration that itself lives in such a
file. Each correction is added to the recorded replacements (names/occurrences) and the file is rewritten from its
base text, so that tools/check_final.py still reproduces the tree. Found by compiling those files against the built
projects (16 December 2026)."""
import gzip, json, os, sys
REPO = '/home/claude/alpoge-lean-readable'; BASE = '/home/claude/grh/levent/rename/base/projects'
PD = dict(l.rstrip('\n').split('\t') for l in open(REPO + '/tools/projects.tsv'))
FIX = [  # project, final module, line (from 1), old namespace word, new
    ('project-zilber-pink', 'P.FlatIntegralEstimates.SignTypeTables.TendstoFilterGt', 16, 'HyperbolicUniformPointsCondition', 'Ultralimits'),
    ('project-zilber-pink', 'P.GaloisGaussianGeometry.BaseGeometryExistence.FullCardIdentity', 15, 'FactPrimeTheory', 'PrimePowerModules'),
    ('project-zeros', 'P.ArtinLFunctions.ArtinHolomorphy.ArtinLSeries', 8, 'ArtinLSeriesImpl', 'ArtinLSeries'),
]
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
for proj in sorted({f[0] for f in FIX}):
    op = f'{REPO}/names/occurrences/{proj}.jsonl.gz'
    recs = [json.loads(l) for l in gzip.open(op, 'rt', encoding='utf-8')]
    for _, mod, ln, old, new in [f for f in FIX if f[0] == proj]:
        r = next(x for x in recs if x[1] == mod); base = open(f'{BASE}/{PD[proj]}/src/{r[0].replace(".", "/")}.lean', encoding='utf-8', newline='').read()
        line = base.split('\n')[ln - 1]; v = r[2].setdefault(str(ln - 1), [0])
        covered = [(v[j], v[j] + v[j + 1]) for j in range(1, len(v), 3)]; add = []; p = 0
        while True:
            a = line.find(old + '.', p)
            if a < 0: break
            p = a + 1
            if a > 0 and (line[a - 1].isalnum() or line[a - 1] in '_.'): continue
            if any(x <= a < y for x, y in covered): continue
            add.append((a, len(old), new))
        assert add, (mod, ln)
        tr = sorted([(v[j], v[j + 1], v[j + 2]) for j in range(1, len(v), 3)] + add)
        r[2][str(ln - 1)] = [v[0]] + [x for t in tr for x in t]
        r[2] = {k: r[2][k] for k in sorted(r[2], key=int)}
        path = f'{REPO}/projects/{PD[proj]}/src/{mod.replace(".", "/")}.lean'
        before = open(path, encoding='utf-8', newline='').read(); after = apply(base, r[2])
        d = [(i + 1, x, y) for i, (x, y) in enumerate(zip(before.split('\n'), after.split('\n'))) if x != y]
        assert len(d) == 1 and d[0][0] == ln and len(before.split('\n')) == len(after.split('\n')), d
        print(f'{PD[proj]}/src/{mod.replace(".", "/")}.lean:{ln}: {len(add)} reference(s) {old}. -> {new}.')
        open(path, 'w', encoding='utf-8', newline='').write(after)
    with gzip.open(op, 'wt', encoding='utf-8') as f:
        for r in recs: f.write(json.dumps(r, ensure_ascii=False, separators=(',', ':')) + '\n')
