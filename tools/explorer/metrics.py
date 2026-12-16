"""Graph metrics of the explorer: cones, users, depths and the dominator tree below a set of roots.

Shared by build_data.py (a whole project) and build_views.py (the part of a project a proof file imports).
"""
import sys
from collections import defaultdict


def metrics(N, deps, loc, roots):
    """deps[i]: sorted dependencies of declaration i; loc[i]: its lines; roots: declarations at the top.
    Returns cone, coneLoc, tusers, used, height, depth, idom, excl, exclLoc (lists over declarations)."""
    deps = [sorted(d) for d in deps]
    rset = set(roots)
    users = [[] for _ in range(N)]
    for i, ds in enumerate(deps):
        for t in ds: users[t].append(i)
    # strongly connected components (iterative Tarjan); comp ids are in reverse topological order
    index = [0] * N; low = [0] * N; onst = [False] * N; comp = [-1] * N
    st = []; cnt = 1; ncomp = 0
    for s0 in range(N):
        if index[s0]: continue
        work = [(s0, 0)]
        while work:
            v, pi = work.pop()
            if pi == 0:
                index[v] = low[v] = cnt; cnt += 1; st.append(v); onst[v] = True
            rec = False
            ds = deps[v]
            while pi < len(ds):
                w = ds[pi]; pi += 1
                if not index[w]:
                    work.append((v, pi)); work.append((w, 0)); rec = True; break
                elif onst[w]: low[v] = min(low[v], index[w])
            if rec: continue
            if low[v] == index[v]:
                while True:
                    w = st.pop(); onst[w] = False; comp[w] = ncomp
                    if w == v: break
                ncomp += 1
            if work:
                u = work[-1][0]; low[u] = min(low[u], low[v])
    big = defaultdict(list)
    for v in range(N): big[comp[v]].append(v)
    cyc = [vs for vs in big.values() if len(vs) > 1]
    print(f'{ncomp} components; {len(cyc)} nontrivial cycles (sizes {sorted(map(len, cyc), reverse=True)[:10]})', file=sys.stderr)
    # cones on the condensation, as bitsets over nodes.  comp ids: dependencies have smaller ids.
    cmask = [0] * ncomp
    for cid in range(ncomp):
        m = 0
        for v in big[cid]:
            m |= 1 << v
            for w in deps[v]:
                if comp[w] != cid: m |= cmask[comp[w]]
        cmask[cid] = m
    cone = [0] * N; cone_loc = [0] * N
    # lines of the cone: popcount is cheap, weighted sums need a pass; do it with numpy-free trick
    for cid in range(ncomp):
        m = cmask[cid]
        k = m.bit_count()
        for v in big[cid]: cone[v] = k - 1
    # transitive users
    umask = [0] * ncomp
    for cid in range(ncomp - 1, -1, -1):
        m = 0
        for v in big[cid]:
            m |= 1 << v
            for w in users[v]:
                if comp[w] != cid: m |= umask[comp[w]]
        umask[cid] = m
    tusers = [umask[comp[v]].bit_count() - 1 for v in range(N)]
    # weighted cone (lines): iterate bits only for a sample is too slow in general; use bytes
    try:
        import numpy as np
        locarr = np.array(loc, dtype=np.int64)
        nbytes = (N + 7) // 8
        for cid in range(ncomp):
            bits = np.unpackbits(np.frombuffer(cmask[cid].to_bytes(nbytes, 'little'), dtype=np.uint8), bitorder='little')[:N]
            s = int(locarr[bits.astype(bool)].sum())
            for v in big[cid]: cone_loc[v] = s
    except ImportError:
        print('numpy missing: cone line counts omitted', file=sys.stderr)

    rmask = 0
    for r in roots: rmask |= cmask[comp[r]]
    used = [(rmask >> v) & 1 for v in range(N)]
    # depth below the roots (longest path) and height above the leaves
    height = [0] * N
    for cid in range(ncomp):
        h = 0
        for v in big[cid]:
            for w in deps[v]:
                if comp[w] != cid: h = max(h, height[w] + 1)
        for v in big[cid]: height[v] = h
    depth = [-1] * N
    for cid in range(ncomp - 1, -1, -1):
        d = -1
        for v in big[cid]:
            if v in rset: d = max(d, 0)
            for w in users[v]:
                if comp[w] != cid and depth[w] >= 0: d = max(d, depth[w] + 1)
        for v in big[cid]: depth[v] = d
    # dominators with respect to a virtual root above the theorems of Main (on the condensation)
    VR = ncomp
    cidom = [-1] * (ncomp + 1); cdepth = [0] * (ncomp + 1)
    cidom[VR] = VR

    def lca(x, y):
        while x != y:
            if cdepth[x] < cdepth[y]: y = cidom[y]
            else: x = cidom[x]
        return x
    rootcomps = {comp[r] for r in roots}
    for cid in range(ncomp - 1, -1, -1):
        preds = set()
        if cid in rootcomps: preds.add(VR)
        for v in big[cid]:
            for w in users[v]:
                c2 = comp[w]
                if c2 != cid and cidom[c2] != -1: preds.add(c2)
        if not preds: continue
        it = iter(preds); d = next(it)
        for p2 in it: d = lca(d, p2)
        cidom[cid] = d; cdepth[cid] = cdepth[d] + 1
    idom = [-1] * N
    for v in range(N):
        d = cidom[comp[v]]
        idom[v] = -1 if d in (-1, VR) else min(big[d])
    # size of the dominated subtree (declarations used only through v)
    dom_n = [1] * ncomp; dom_loc = [sum(loc[v] for v in big[c]) for c in range(ncomp)]
    for cid in sorted(range(ncomp), key=lambda c: -cdepth[c]):
        d = cidom[cid]
        if d not in (-1, VR):
            dom_n[d] += dom_n[cid] + len(big[cid]) - 1; dom_loc[d] += dom_loc[cid]
    excl = [dom_n[comp[v]] - 1 for v in range(N)]
    excl_loc = [dom_loc[comp[v]] for v in range(N)]
    return dict(cone=cone, coneLoc=cone_loc, tusers=tusers, used=used, height=height, depth=depth,
                idom=idom, excl=excl, exclLoc=excl_loc)
