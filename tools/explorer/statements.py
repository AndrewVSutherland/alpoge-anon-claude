"""The views of the explorer: one per proof file of the release, named after the published statement
(and its part, when the statement is proved in several parts).

Source: the verification's target lists, one TSV per project with the columns
proof file, challenge module, proof module, theorems (space separated), statements (' | ' separated).
"""
import os, re

PROJECTS = ['project-01', 'project-02', 'project-03', 'project-04', 'project-05', 'project-06', 'project-07', 'project-08',
            'project-09', 'project-10', 'project-11', 'project-12', 'project-13', 'project-zeros', 'project-zilber-pink']


def load_views(targets_dir):
    rows = []
    for p in PROJECTS:
        for line in open(os.path.join(targets_dir, p + '.tsv'), encoding='utf-8'):
            f = line.rstrip('\n').split('\t')
            if len(f) < 5: continue
            base = re.sub(r'Proved[A-Z]*$', '', f[0])
            stmts = [s.strip() for s in f[4].split(' | ')]
            names = []
            for s in stmts:
                for m in re.finditer(r'\b' + re.escape(base) + r'\.[A-Za-z_][A-Za-z0-9_]*', s):
                    if m[0] not in names: names.append(m[0])
            rows.append(dict(proof=f[0], project=p, module=f[2], thms=f[3].split(), stmts=stmts, base=base, names=names))
    count = {}
    for r in rows: count[r['base']] = count.get(r['base'], 0) + 1
    for r in rows:
        part = r['names'][0].split('.', 1)[1] if r['names'] else r['proof']
        r['part'] = part if count[r['base']] > 1 else None
        r['id'] = r['base'] + ('.' + part if count[r['base']] > 1 else '')
    rows.sort(key=lambda r: (r['base'].lower(), r['id']))
    ids = [r['id'] for r in rows]
    assert len(set(ids)) == len(ids), ids
    for r in rows: r['others'] = [x['id'] for x in rows if x['base'] == r['base'] and x is not r]
    return rows
