#!/usr/bin/env python3
"""final module names of the files of one project that were edited after the release (edits/edits.patch)"""
import sys, re, pickle
P = sys.argv[1]; REPO = '/home/claude/alpoge-lean-readable'
D = dict(l.rstrip('\n').split('\t') for l in open(REPO + '/tools/projects.tsv'))[P]
mm = pickle.load(open('/home/claude/grh/levent/rename/data/map-final.pkl', 'rb'))['modmap'].get(P, {})
for l in open(REPO + '/edits/edits.patch', encoding='utf-8'):
    m = re.match(r'^\+\+\+ b/projects/' + re.escape(D) + r'/src/(.*)\.lean$', l.rstrip('\n'))
    if m: o = m.group(1).replace('/', '.'); print(mm.get(o, o))
