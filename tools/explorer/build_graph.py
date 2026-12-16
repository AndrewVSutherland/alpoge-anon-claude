#!/usr/bin/env python3
"""Lay out the dependency graph of an edition as nested blueprint graphs.

Input:  a graph.json.gz (from build_views.py).   Output: layout.json.gz next to it.

Nesting is by the dominator tree below the roots (the theorem proving a statement): the *interior* of a declaration P
holds exactly the declarations whose every use by the roots passes through P.  Each
interior is a frame with its own coordinates; the viewer draws it scaled down inside the card of
P, so that zooming into a card enters its interior.  A frame of P contains
  * a card for each child that has an interior of its own, and for each childless child (if there
    are more than LEAFLIM of those, only for the ones used by P alone), laid out as a layered
    graph by Graphviz `dot`, prerequisites above.  An arrow a -> b says that b, or something in
    the interior of b, depends on a: directly (flag 1), or only through the shared declarations
    (flag 0).  Arrows implied by others are left out (transitive reduction);
  * P itself at the bottom (the "head"), with an arrow from every card nothing else points to;
  * in large frames, a tile "shared" for the remaining childless children, which several parts
    use; its interior sorts them by folder and file, as tiles and finally cards, without arrows.
Every declaration has exactly one card (besides the head inside its own frame); those that do
not occur in the proof terms of the roots are under a tile of the outermost frame.
"""
import argparse, gzip, json, subprocess, sys
from collections import defaultdict

CW, BAR, TL, MAXLINES = 220, 22, 4.4, 14      # card width, name bar, text line, most lines shown
DEVH, TILEH = 152, 152                        # card with an interior: thumbnail + name bar
GAP = 12                                      # gaps in grids
LEAFLIM = 24                                  # more childless children than this: "shared" tile
GRIDLIM = 36                                  # most cards / tiles in one grid before subdividing
WIDELIM = 40                                  # more cards than this in a graph: bound the row width
PT = 72.0
LEAF, DEV, HEAD, TILE = 0, 1, 2, 3


def run_dot(graphs):
    """graphs: list of (nodes {key: (w, h)}, edges [(a, b, minlen)], layers {key: row} or None).
    Returns (pos, splines, W, H) for each."""
    src = []
    for k, (nodes, edges, layers) in enumerate(graphs):
        # large graphs: bounded effort in crossing minimisation and in network simplex (on a frame
        # of 1,228 cards, 22 s instead of 508 s)
        quick = ' mclimit=0.1; nslimit=1;' if len(nodes) > 300 else ''
        src.append(f'digraph g{k} {{ rankdir=TB; nodesep=0.22; ranksep=0.7;{quick} node [shape=box, fixedsize=true, label=""]; edge [arrowhead=none];')
        for n, (w, h) in nodes.items():
            src.append(f'  n{n} [width={w / PT:.4f}, height={h / PT:.4f}];')
        for a, b, ml in edges:
            src.append(f'  n{a} -> n{b}' + (f' [minlen={ml}];' if ml > 1 else ';'))
        if layers:                       # rows fixed in advance: one invisible spine node per row
            top = max(layers.values())
            for L in range(top + 1):
                src.append(f'  {{ rank=same; L{L} [style=invis, width=0.01, height=0.01]; ' + ' '.join(f'n{n};' for n, l in layers.items() if l == L) + ' }')
            for L in range(top, 0, -1): src.append(f'  L{L} -> L{L - 1} [style=invis];')
        src.append('}')
    import time; t0 = time.time()
    out = subprocess.run(['dot', '-Tplain'], input='\n'.join(src), capture_output=True, text=True, check=True).stdout
    if time.time() - t0 > 5: print(f'dot: {len(graphs)} graphs, {sum(len(g[0]) for g in graphs)} nodes, largest {max(len(g[0]) for g in graphs)}: {time.time() - t0:.1f} s', file=sys.stderr)
    res, cur = [], None
    for line in out.split('\n'):
        p = line.split()
        if not p: continue
        if p[0] == 'graph':
            cur = dict(W=float(p[2]) * PT, H=float(p[3]) * PT, pos={}, spl=[])
        elif p[0] == 'node':
            if p[1][0] == 'n': cur['pos'][int(p[1][1:])] = (float(p[2]) * PT, float(p[3]) * PT)
        elif p[0] == 'edge':
            if p[1][0] != 'n': continue
            n = int(p[3]); pts = [float(x) * PT for x in p[4:4 + 2 * n]]
            cur['spl'].append((int(p[1][1:]), int(p[2][1:]), pts))
        elif p[0] == 'stop':
            H = cur['H']
            pos = {k: (x, H - y) for k, (x, y) in cur['pos'].items()}                 # centres, y down
            spl = [(a, b, [v if j % 2 == 0 else H - v for j, v in enumerate(pts)]) for a, b, pts in cur['spl']]
            res.append((pos, spl, cur['W'], H)); cur = None
    assert len(res) == len(graphs)
    return res


def layout(g):
    """The nested graphs of a graph.json object (as written by build_data.py / build_views.py)."""
    N = len(g['name']); idom = g['idom']; used = g['used']
    deps = [d[::2] for d in g['deps']]
    paths = [f['path'] for f in g['files']]
    kids = defaultdict(list)
    for i in range(N):
        if used[i]: kids[idom[i]].append(i)
    depth = [-1] * N
    st = list(kids[-1])
    for r in st: depth[r] = 0
    while st:
        v = st.pop()
        for c in kids[v]: depth[c] = depth[v] + 1; st.append(c)

    def anc_at(u, d):
        while depth[u] > d: u = idom[u]
        return u
    # every dependency u -> t becomes one edge among the children of P = idom(t) (or from P itself)
    luse = defaultdict(lambda: defaultdict(set))       # P -> t -> {x}: x (a child of P, or P) uses t
    for u in range(N):
        if not used[u]: continue
        for t in deps[u]:
            P = idom[t]
            x = P if u == P else anc_at(u, depth[t])
            if x != t: luse[P][t].add(x)

    def nlines(i):
        end = g['bl'][i] or g['l1'][i]
        return max(1, min(MAXLINES, end - g['l0'][i] + 1))
    cardh = [round(BAR + TL * nlines(i) + 5, 1) for i in range(N)]

    frames = []            # dicts: o (owner decl, -1 root, -2 group), l, n, W, H, it, e
    loc = [None] * N

    def new_frame(**kw):
        frames.append(dict(it=[], e=[], **kw)); return len(frames) - 1

    def grid(sizes, aspect=1.75):
        """Masonry of items of width CW: positions and the extent, close to the given aspect."""
        n = len(sizes); best = None
        for k in range(1, n + 1):
            hs = [0.0] * k; pos = []
            for w, h in sizes:
                c = min(range(k), key=lambda j: hs[j])
                pos.append((c * (CW + GAP), hs[c])); hs[c] += h + GAP
            W, H = k * (CW + GAP) - GAP, max(hs) - GAP
            score = abs((W / H) / aspect - 1) if W / H < aspect else abs((W / H) / aspect - 1) * 0.6
            if best is None or score < best[0]: best = (score, pos, W, H)
            if W / H > aspect * 1.6: break
        return best[1], best[2], best[3]

    def group_frame(decls, label, prefix, aspect=1.75):
        """A frame of tiles / cards for a set of declarations, subdivided along the file path."""
        f = new_frame(o=-2, l=label, n=len(decls))
        decls = sorted(decls)
        if len(decls) <= GRIDLIM:
            pos, W, H = grid([(CW, cardh[c]) for c in decls])
            for c, (x, y) in zip(decls, pos):
                loc[c] = (f, len(frames[f]['it'])); frames[f]['it'].append([LEAF, c, x, y, CW, cardh[c], -1])
        else:
            parts = defaultdict(list)
            step = 2 if prefix == 0 else 1                # the first level: Lib/Adelic, New/Data, ...
            for c in decls:
                comps = paths[g['file'][c]].split('/')
                k = min(prefix + step, len(comps))
                parts['/'.join(comps[prefix:k]) + ('' if k == len(comps) else '/') if prefix < len(comps) else '.'].append(c)
            if len(parts) == 1 and next(iter(parts)) != '.':      # nothing to choose: go a level down
                frames.pop(); return group_frame(decls, label, prefix + step, aspect)
            if len(parts) == 1:                                    # one big file: chunks in source order
                parts = {f'{k * GRIDLIM + 1}–{min(len(decls), (k + 1) * GRIDLIM)}': decls[k * GRIDLIM:(k + 1) * GRIDLIM]
                         for k in range(-(-len(decls) // GRIDLIM))}
            keys = list(parts) if len(parts) and not next(iter(parts)).endswith(('/', '.')) and '–' in next(iter(parts)) else sorted(parts)
            pos, W, H = grid([(CW, TILEH)] * len(keys), aspect if len(keys) > 6 else 1.75)
            for key, (x, y) in zip(keys, pos):
                child = group_frame(parts[key], key.rstrip('/') + ('' if key.endswith('/') or '–' in key else '.lean'), prefix + step)
                frames[child]['up'] = (f, len(frames[f]['it']))
                frames[f]['it'].append([TILE, -1, x, y, CW, TILEH, child])
        frames[f]['W'] = round(W, 1); frames[f]['H'] = round(H, 1)
        return f

    # frames of declarations, deepest first, one dot run per depth
    bydepth = defaultdict(list)
    for P in kids:
        if kids[P]: bydepth[depth[P] if P >= 0 else -1].append(P)
    frame_of = {}
    stats = defaultdict(int)
    unused = [i for i in range(N) if not used[i]]
    for d in sorted(bydepth, reverse=True):
        jobs = []
        for P in bydepth[d]:
            C = kids[P]; use = luse[P]
            leaves = [c for c in C if not kids[c]]; devs = [c for c in C if kids[c]]
            if len(leaves) <= LEAFLIM: S, shelf = devs + leaves, []
            else:
                S = devs + [t for t in leaves if use[t] <= {P}]
                shelf = [t for t in leaves if not use[t] <= {P}]
            Sset = set(S); users = defaultdict(set)
            for t, us in use.items():
                for x in us:
                    if x != P: users[t].add(x)
            reach = {}                                    # s -> the cards that depend on s
            for s in S:
                seen, stack, out = {s}, [s], set()
                while stack:
                    v = stack.pop()
                    for x in users[v]:
                        if x not in seen:
                            seen.add(x); stack.append(x)
                            if x in Sset: out.add(x)
                reach[s] = out
            edges = []
            for s in S:
                for x in reach[s]:
                    if not any(x in reach[m] for m in reach[s] if m != x):
                        edges.append((s, x, 1 if x in use[s] else 0))
            hasuser = {s for s, _, _ in edges}
            sinks = [s for s in S if s not in hasuser]
            if P >= 0: edges += [(s, P, 1 if P in use[s] else 0) for s in sinks]
            jobs.append((P, S, shelf, edges))
        graphs = []
        for P, S, shelf, edges in jobs:
            nodes = {c: (CW, DEVH if kids[c] else cardh[c]) for c in S}
            if P >= 0: nodes[P] = (CW, cardh[P])
            indeg = defaultdict(int); outdeg = defaultdict(int)
            for s, x, _ in edges: indeg[x] += 1; outdeg[s] += 1
            # cards that feed a single card and need nothing here: stagger them over several ranks,
            # so that a card with many such inputs does not make one very wide row (cf. `unflatten`)
            fan = defaultdict(list)
            for s, x, _ in edges:
                if indeg[s] == 0 and outdeg[s] == 1: fan[x].append(s)
            ml = {}
            for x, ss in fan.items():
                span = max(1, round((len(ss) / 2.0) ** 0.5))
                for k, s in enumerate(ss): ml[s] = 1 + k % span
            layers = None
            if len(nodes) > WIDELIM:
                # many cards: bound the width of the rows (dot alone makes few, very wide rows).
                # Rows are counted from the bottom; a card goes in the lowest row above all its
                # users that still has room (Coffman-Graham style), longest chains first.
                wmax = max(6, round((1.5 * len(nodes)) ** 0.5))
                us = defaultdict(list)
                for s, x, _ in edges: us[s].append(x)
                lp = {}
                def longest(v):
                    if v not in lp: lp[v] = 1 + max((longest(x) for x in us[v]), default=-1)
                    return lp[v]
                for v in nodes: longest(v)
                layers, count = {}, defaultdict(int)
                for v in sorted(nodes, key=lambda v: (lp[v], -len(us[v]), v)):
                    L = max([lp[v]] + [layers[x] + 1 for x in us[v]])
                    while count[L] >= wmax: L += 1
                    layers[v] = L; count[L] += 1
                ml = {}
            graphs.append((nodes, [(s, x, ml.get(s, 1)) for s, x, _ in edges], layers))
        layouts = run_dot(graphs)
        for (P, S, shelf, edges), (pos, spl, GW, GH) in zip(jobs, layouts):
            f = new_frame(o=P)
            frame_of[P] = f
            it = frames[f]['it']; idx = {}
            oy = 0.0
            extra = []
            if shelf: extra.append((shelf, 'shared'))
            if P == -1 and unused: extra.append((unused, 'not used in the proof'))
            ex = 0.0; eh = 0.0
            for decls, label in extra:                      # tiles above the graph, at 40% where there is room
                child = group_frame(decls, label, 0, 5.0)
                frames[child]['up'] = (f, len(it))
                cw, ch = frames[child]['W'] + 60, frames[child]['H'] + 60
                w = min(max(CW, cw * 0.4 + 8), max(CW, GW - ex))
                h = max(TILEH, (w - 8) * ch / cw + BAR + 7) if w > CW else TILEH
                it.append([TILE, -1, round(ex, 1), 0.0, round(w, 1), round(h, 1), child]); ex += w + 2 * GAP; eh = max(eh, h)
                stats['shelved'] += len(decls)
            if extra: oy = eh + 50
            for c in (S + [P] if P >= 0 else S):
                cx, cy = pos[c]; w, h = (CW, cardh[c]) if c == P or not kids[c] else (CW, DEVH)
                idx[c] = len(it)
                typ = HEAD if c == P else DEV if kids[c] else LEAF
                if c != P: loc[c] = (f, len(it))
                it.append([typ, c, round(cx - w / 2, 1), round(oy + cy - h / 2, 1), w, h, frame_of[c] if typ == DEV else -1])
                if typ == DEV: frames[frame_of[c]]['up'] = (f, idx[c])
                stats[typ] += 1
            fl = {(s, x): k for s, x, k in edges}
            for s, x, pts in spl:
                frames[f]['e'].append([idx[s], idx[x], fl[(s, x)]] + [round(v + (oy if j % 2 else 0), 1) for j, v in enumerate(pts)])
            frames[f]['W'] = round(max(GW, ex - 2 * GAP), 1); frames[f]['H'] = round(oy + GH, 1)
    root = frame_of[-1]
    assert all(loc[i] is not None for i in range(N)), [g['name'][i] for i in range(N) if loc[i] is None][:5]
    out = dict(root=root, frames=frames, loc=loc,
               const=dict(CW=CW, BAR=BAR, TL=TL, MAXLINES=MAXLINES, DEVH=DEVH))
    data = json.dumps(out, separators=(',', ':'), ensure_ascii=False).encode()
    ne = sum(len(f['e']) for f in frames)
    big = sorted(frames, key=lambda f: -len(f['it']))[:6]
    print(f'{len(frames)} frames ({len(frame_of)} of declarations), {stats[LEAF]} + {stats[DEV]} cards in graphs, '
          f'{stats["shelved"]} under tiles, {ne} arrows; {len(data) / 1e6:.1f} MB', file=sys.stderr)
    for f in big:
        print('  ', g['name'][f['o']] if f['o'] >= 0 else f.get('l', 'root'), len(f['it']), 'items', len(f['e']), 'arrows',
              f"{f['W']:.0f} x {f['H']:.0f}", file=sys.stderr)
    return data


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--data', required=True, help='directory with graph.json.gz; layout.json.gz is written next to it')
    a = ap.parse_args()
    g = json.load(gzip.open(f'{a.data}/graph.json.gz'))
    data = layout(g)
    open(f'{a.data}/layout.json.gz', 'wb').write(gzip.compress(data, 9, mtime=0))


if __name__ == '__main__':
    main()
