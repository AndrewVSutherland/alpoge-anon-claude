#!/usr/bin/env python3
"""Cut a project's data into views, one per proof file of a published statement.

A view holds the proof file and every module it imports (the part of the project that Lean builds
for it), with the theorems of the proof file as the roots: everything below them (cones, users,
the dominator tree, the nested graphs) is recomputed for that part alone.
Input: the project graph (build_data.py).  Output: <out>/<view id>/graph.json.gz and layout.json.gz.
Arrays over declarations are in the project's order restricted to the view; `pidx` maps a view's
declaration to the project's (for the project's ext.json.gz).
"""
import argparse, gzip, json, os, sys, time
from metrics import metrics
from statements import load_views
from build_graph import layout


def jdump(obj, path):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    data = json.dumps(obj, ensure_ascii=False, separators=(',', ':')).encode()
    with open(path + '.tmp', 'wb') as f: f.write(gzip.compress(data, 9, mtime=0))
    os.replace(path + '.tmp', path)
    return len(data)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--project', required=True)
    ap.add_argument('--only', help='only the view of this proof file (when the project data is split by proof file)')
    ap.add_argument('--graph', required=True, help='the project graph.json.gz')
    ap.add_argument('--targets', required=True, help='directory of <project>.tsv')
    ap.add_argument('--out', required=True, help='site/data/views')
    a = ap.parse_args()
    g = json.load(gzip.open(a.graph))
    N = len(g['name']); F = g['files']
    fidx = {f['orig']: k for k, f in enumerate(F)}
    PER_NODE = ['name', 'orig', 'ev', 'file', 'l0', 'l1', 'sl', 'kw', 'bl', 'bc', 'kind', 'thm', 'flags', 'named', 'extN', 'extT']
    for v in load_views(a.targets):
        if v['project'] != a.project or (a.only and v['proof'] != a.only): continue
        t0 = time.time()
        pf = fidx.get(v['module'])
        if pf is None: sys.exit(f'{v["id"]}: proof module {v["module"]} not in the project data')
        seen, st = {pf}, [pf]                       # import closure of the proof file
        while st:
            for j in F[st.pop()]['imports']:
                if j not in seen: seen.add(j); st.append(j)
        files = sorted(seen)
        fmap = {f: k for k, f in enumerate(files)}
        keep = [i for i in range(N) if g['file'][i] in fmap]
        nmap = {i: k for k, i in enumerate(keep)}
        n = len(keep)
        out = dict(project=a.project, data=g['project'], kinds=g['kinds'], evidence=g['evidence'])   # data: the data set (ext.json.gz)
        out['files'] = [dict(F[f], imports=[fmap[j] for j in F[f]['imports'] if j in fmap]) for f in files]
        for key in PER_NODE: out[key] = [g[key][i] for i in keep]
        out['file'] = [fmap[f] for f in out['file']]
        out['priv'] = {nmap[int(i)]: s for i, s in g['priv'].items() if int(i) in nmap}
        out['pidx'] = keep
        deps, dropped = [], 0
        for i in keep:
            d = g['deps'][i]; e = []
            for k in range(0, len(d), 2):
                if d[k] in nmap: e += [nmap[d[k]], d[k + 1]]
                else: dropped += 1
            deps.append(e)
        out['deps'] = deps
        roots, info = [], []
        for r, ri in zip(g['roots'], g['rootInfo']):
            if ri['proof'] == v['proof']: roots.append(nmap[r]); info.append(ri)
        if len(roots) != len(v['thms']): sys.exit(f'{v["id"]}: {len(roots)} roots for {len(v["thms"])} theorems')
        out['roots'] = roots; out['rootInfo'] = info
        loc = [out['l1'][k] - out['l0'][k] + 1 for k in range(n)]
        M = metrics(n, [deps[k][::2] for k in range(n)], loc, roots)
        out.update(M)
        byname = {}
        for k in range(n): byname.setdefault(out['name'][k], k)
        out['view'] = dict(id=v['id'], base=v['base'], part=v['part'], proof=v['proof'], stmts=v['stmts'],
                           stmtDecls=[byname[s] for s in v['names'] if s in byname], others=v['others'])
        d = os.path.join(a.out, v['id'])
        gsz = jdump(out, os.path.join(d, 'graph.json.gz'))
        with open(os.path.join(d, 'summary.json'), 'w') as f:
            json.dump(dict(id=v['id'], project=a.project, files=len(files), lines=sum(F[k]['lines'] for k in files),
                           decls=n, used=sum(M['used']), roots=[out['name'][r] for r in roots]), f)
        lay = layout(out)
        with open(os.path.join(d, 'layout.json.gz.tmp'), 'wb') as f: f.write(gzip.compress(lay, 9, mtime=0))
        os.replace(os.path.join(d, 'layout.json.gz.tmp'), os.path.join(d, 'layout.json.gz'))
        print(f'{v["id"]}: {len(files)} of {len(F)} files, {n} of {N} declarations, {sum(M["used"])} below the roots; '
              f'{dropped} dependencies leave the view; graph {gsz / 1e6:.1f} MB, layout {len(lay) / 1e6:.1f} MB raw; '
              f'{time.time() - t0:.0f} s', file=sys.stderr)


if __name__ == '__main__':
    main()
