"""Shared loaders for the renaming work (all paths absolute)."""
import csv, gzip, json, os, pickle, re, collections, glob
REPO = '/home/claude/alpoge-lean-readable'
WORK = '/home/claude/grh/levent/rename'
SRC = WORK + '/base'            # the tree before the final renaming (a frozen copy of the repository's projects/)
VIEWS = REPO + '/explorer/data/views'
PD = {l.split('\t')[0]: l.split('\t')[1].strip() for l in open(REPO + '/tools/projects.tsv')}
GOOD_EV = {'published equality', 'published target', 'published theorem type'}

def load_ids():
    code2word, ev = {}, {}
    for r in csv.DictReader(open(REPO + '/names/identifiers.tsv'), delimiter='\t'):
        code2word[r['original']] = r['readable']; ev[r['readable']] = r['evidence']
    return code2word, ev

def src_path(project, path):
    return f"{SRC}/projects/{PD[project]}/src/{path}.lean"

def load_master(rebuild=False):
    p = WORK + '/data/master.pkl'
    if os.path.exists(p) and not rebuild:
        return pickle.load(open(p, 'rb'))
    decls = {}
    for v in sorted(os.listdir(VIEWS)):
        g = json.load(gzip.open(f'{VIEWS}/{v}/graph.json.gz'))
        F, K, pr = g['files'], g['kinds'], g['project']
        for i, n in enumerate(g['name']):
            d = decls.get(n)
            f = F[g['file'][i]]
            if d is None:
                d = decls[n] = dict(orig=g['orig'][i], kind=K[g['kind'][i]], mods=set(), loc={}, used=set(), views=set())
            d['mods'].add(f['orig']); d['views'].add(v)
            d['loc'].setdefault(pr, (f['path'], g['l0'][i], g['l1'][i]))
            if g['used'][i]: d['used'].add(v)
    pickle.dump(decls, open(p, 'wb'))
    return decls

def u16map(line):
    m = [0]
    for i, ch in enumerate(line):
        for _ in range(2 if ord(ch) > 0xFFFF else 1): m.append(i + 1)
    return m

def strip_private(n):
    if n.startswith('_private.'):
        i = n.find('.0.')
        return n[i + 3:] if i >= 0 else n
    return n

def ilean_files(project):
    d = f'{WORK}/data/ileans/{project}'
    for f in glob.glob(d + '/**/*.ilean', recursive=True):
        yield os.path.relpath(f, d)[:-6], f
