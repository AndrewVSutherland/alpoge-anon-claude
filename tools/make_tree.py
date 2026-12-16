#!/usr/bin/env python3
"""Assemble projects/ from the readable edition and the edited original tree.

projects/<name>/ is the readable edition's project (readable/<project-NN>/), with every file that the edits changed
(git diff between the release commit and HEAD of the edited original tree) replaced by the readable rendering of the
edited original file, made with the readable edition's own renaming (names/*.tsv). Unchanged files are copied as
they are. For each edited file the script first checks that renaming the release's original of it reproduces the
edition's file exactly, so the edited files are rendered exactly as the edition renders the rest.
usage: make_tree.py <readable edition root> <edited tree (git)> <release commit> <out root>
"""
import sys, os, shutil, subprocess, random, csv
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'edition'))
from readable import Edition
RD, FIX, BASE, OUT = sys.argv[1:5]
here = os.path.dirname(os.path.abspath(__file__))
names = dict(l.rstrip('\n').split('\t') for l in open(os.path.join(here, 'projects.tsv')))
git = lambda *a: subprocess.run(['git', '-C', FIX] + list(a), check=True, capture_output=True, text=True).stdout
changed = [p for p in git('diff', '--name-only', BASE, 'HEAD').split() if p.endswith('.lean')]
os.makedirs(os.path.join(OUT, 'projects'), exist_ok=True)
for proj, new in names.items():
    src, dst = os.path.join(RD, 'readable', proj), os.path.join(OUT, 'projects', new)
    if os.path.exists(dst): shutil.rmtree(dst)
    shutil.copytree(src, dst, ignore=shutil.ignore_patterns('.lake', 'lake-packages'))
    ed = Edition(os.path.join(RD, 'names'), proj)
    mine = [p for p in changed if p.startswith(proj + '/')]
    for p in mine:
        rel = p[len(proj) + 1:]                      # src/P/M71738.lean
        assert rel.startswith('src/') and rel.endswith('.lean'), p
        mod = rel[4:-5].replace('/', '.')            # P.M71738
        rmod = ed.module(mod)                        # P.ModularArithmetic.ZModStar
        target = os.path.join(dst, 'src', *rmod.split('.')) + '.lean'
        assert os.path.exists(target), (p, target)
        orig = git('show', f'{BASE}:{p}')
        assert ed.file(mod, orig)[0] == open(target, encoding='utf-8').read(), (p, 'edition mismatch')
        new_text = ed.file(mod, open(os.path.join(FIX, p), encoding='utf-8').read())[0]
        open(target, 'w', encoding='utf-8').write(new_text)
        print(f'{new}: {rmod}  (edited)')
    print(f'{new}: {len(mine)} edited files')
