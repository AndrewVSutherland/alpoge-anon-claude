#!/usr/bin/env python3
"""For the explorer of the published repository: the release's (coded) name of every constant and module of one
project, keyed by its name in the repository. Constant names come from the extraction of the edited release (the v2
run), renamed with the edition's renaming; module paths additionally go through the repository's directory layout.
usage: orig_names.py <project> <extract.jsonl.zst of the edited release>... > out.tsv   (lines: kind <TAB> repository name <TAB> original)"""
import sys, os, json, re, subprocess
from readable import Edition
P = sys.argv[1]; NAMES = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'names')
ed = Edition(NAMES, P)
lay = dict(l.rstrip('\n').split('\t') for l in list(open(f'{NAMES}/directory-layout.tsv'))[1:])
PRIV = re.compile(r'^_private\.((?:[A-Za-z0-9_]+\.)*?[A-Za-z0-9_]+)\.(\d+)\.')
def newmod(m): return lay.get(ed.module(m), ed.module(m))
out = {}
for x in sys.argv[2:]:
    names = None; consts = []
    for l in subprocess.run(['zstd', '-dc', x], capture_output=True, check=True).stdout.decode().splitlines():
        o = json.loads(l)
        if 'names' in o: names = o['names']
        elif 'i' in o and 'm' in o: consts.append(o)
    for c in consts:
        n = names[c['i']]; r = ed.name(n, c['m'])
        r = PRIV.sub(lambda m: f'_private.{lay.get(m.group(1), m.group(1))}.{m.group(2)}.', r)
        if r != n: out[('c', r)] = n
        nm = newmod(c['m'])
        if nm != c['m']: out[('m', nm)] = c['m']
for (k, r), n in sorted(out.items()): print(f'{k}\t{r}\t{n}')
