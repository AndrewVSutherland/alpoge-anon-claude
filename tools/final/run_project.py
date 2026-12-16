"""usage: run_project.py <project> <map.pkl> <outdir|-> [--audit N]
map.pkl: dict(pre={current qualified prefix: new word}, word={word: new word}, modmap={project: {module: new module}})"""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool')
from common import *
from rename import *
import multiprocessing as mp, time

def project_index(project):
    """all project constants referenced or defined in the project, with definition (module, range) when known"""
    p = f'{WORK}/data/index-{project}.pkl'
    if os.path.exists(p): return pickle.load(open(p, 'rb'))
    names, defs = set(), {}
    for mod, f in ilean_files(project):
        j = json.load(open(f))
        for k, v in j['references'].items():
            kk = json.loads(k)
            if 'c' not in kk or not PROJ_ROOT.match(kk['c'].get('m', '')): continue
            n = strip_private(kk['c']['n']); names.add(n)
            if v.get('definition'): defs[n] = (mod, tuple(v['definition'][:4]))
    ns = set()
    for n in names:
        ps = n.split('.')
        for i in range(1, len(ps)): ns.add('.'.join(ps[:i]))
    pickle.dump((names, defs, ns), open(p, 'wb'))
    return names, defs, ns

def build_namer(project, pre, word):
    M = load_master()
    names, defs, ns = project_index(project)
    struct_last = collections.defaultdict(list)
    for n, d in M.items():
        if d['kind'] in ('structure', 'class'): struct_last[n.rpartition('.')[2]].append(n)
    N0 = Namer(pre, word, struct_last, {}); N0.explicit = frozenset(defs)
    # parent projections whose parent is ambiguous by word
    need = collections.defaultdict(list)
    for n in names:
        child, _, w = n.rpartition('.')
        if len(w) > 2 and w.startswith('to') and w[2:] in struct_last and n not in pre and w not in word and n not in defs:
            cands = struct_last[w[2:]]
            if len({N0.last(c) for c in cands}) > 1: need[child].append((w, cands))
    toparent = {}
    if need:
        bymod = collections.defaultdict(list)
        for child, lst in need.items():
            if child in M and project in M[child]['loc']: bymod[M[child]['loc'][project][0]].append(child)
        for mod, kids in bymod.items():
            f = f'{WORK}/data/ileans/{project}/{mod}.ilean'
            if not os.path.exists(f): continue
            j = json.load(open(f)); use = collections.defaultdict(list)
            for k, v in j['references'].items():
                kk = json.loads(k)
                if 'c' in kk:
                    for u in v['usages']: use[strip_private(kk['c']['n'])].append(u[0])
            for child in kids:
                path, l0, l1 = M[child]['loc'][project]
                for w, cands in need[child]:
                    hit = [c for c in cands if any(l0 - 1 <= x <= l1 - 1 for x in use.get(c, []))]
                    if len(hit) == 1: toparent[(child, w)] = hit[0]
    N = Namer(pre, word, struct_last, toparent); N.explicit = frozenset(defs)
    # structures of this project: what is in scope as a local name inside their declaration
    kids = collections.defaultdict(list)
    for n in names: kids[n.rpartition('.')[0]].append(n)
    own = {}
    def own_fields(s):
        if s not in own:
            d = {}
            if s in M and project in M[s]['loc']:
                path, l0, l1 = M[s]['loc'][project]
                for c in kids.get(s, ()):
                    df = defs.get(c)
                    if df and df[0] == path and l0 - 1 <= df[1][0] <= l1 - 1 and c.rpartition('.')[2] != 'mk': d[c.rpartition('.')[2]] = c
            own[s] = d
        return own[s]
    def scope(s, seen):
        loc = dict(own_fields(s)); seen.add(s)
        for c in kids.get(s, ()):
            w = c.rpartition('.')[2]
            if w.startswith('to') and w[2:] in struct_last:
                loc.setdefault(w, c)
                par = N.parent(c)
                if par and par not in seen:
                    for k, v in scope(par, seen).items(): loc.setdefault(k, v)
        return loc
    structs = collections.defaultdict(list)
    for s, d in M.items():
        if d['kind'] in ('structure', 'class') and project in d['loc']:
            path, l0, l1 = d['loc'][project]
            loc = scope(s, set())
            if loc: structs[path.replace('/', '.')].append((s, l0, l1, loc))
    return N, ns, need, toparent, names, structs

def mathlib_names():
    p = f'{WORK}/data/mathlib-names.pkl'
    if os.path.exists(p): return pickle.load(open(p, 'rb'))
    ext = frozenset(l.rstrip('\n') for l in open(f'{WORK}/data/dump/mathlib-names.txt', encoding='utf-8'))
    ns = set()
    for n in ext:
        ps = n.split('.')
        for i in range(1, len(ps)): ns.add('.'.join(ps[:i]))
    pickle.dump((ext, frozenset(ns)), open(p, 'wb'))
    return ext, frozenset(ns)

def visibility(project, names, defs, ns):
    """per module, bit masks of the project constants and namespaces it can see (its own and those of the
    modules it imports, following public imports); ids of constants and namespaces"""
    imports = {}
    for mod, f in ilean_files(project):
        j = json.load(open(f)); imports[mod.replace('/', '.')] = [(d[0], False) for d in j.get('directImports', [])]   # every import counts: a file that is not a `module` sees through private imports, and namespaces stay registered
    cid = {}; own_c = collections.defaultdict(int); own_n = collections.defaultdict(int); nid = {}
    for n, (mod, rng) in defs.items():
        m = mod.replace('/', '.')
        i = cid.setdefault(n, len(cid)); own_c[m] |= 1 << i
        ps = n.split('.')
        for k in range(1, len(ps)):
            p = '.'.join(ps[:k]); own_n[m] |= 1 << nid.setdefault(p, len(nid))
    # a `namespace X` command registers X (and its prefixes) even if nothing is declared in it
    src = f'{SRC}/projects/{PD[project]}/src'
    for m in imports:
        try: txt = open(f"{src}/{m.replace('.', '/')}.lean", encoding='utf-8').read()
        except OSError: continue
        if 'namespace' not in txt: continue
        cur = []; st = []
        for line in txt.split('\n'):
            mm = re.match(r'^\s*namespace\s+(\S+)\s*$', line)
            if mm:
                body = mm.group(1).split('.')
                if body[0] == '_root_': cur0 = []; body = body[1:]
                else: cur0 = cur
                for w in body:
                    st.append(('ns', cur)); cur = cur0 + [w] if cur0 is not cur else cur + [w]; cur0 = cur
                    own_n[m] |= 1 << nid.setdefault('.'.join(cur), len(nid))
                continue
            if re.match(r'^\s*(?:public\s+|private\s+|noncomputable\s+|@\[[^\]]*\]\s+)*section(?:\s+\S+)?\s*$', line): st.append(('sec', None)); continue
            if re.match(r'^\s*mutual\s*$', line): st.append(('mutual', None)); continue
            mm = re.match(r'^\s*end(?:\s+(\S+))?\s*$', line)
            if mm and st:
                if st[-1][0] == 'mutual': st.pop(); continue
                for _ in (mm.group(1).split('.') if mm.group(1) else [None]):
                    if not st: break
                    k_, prev = st.pop()
                    if k_ == 'ns': cur = prev
    exp_c, exp_n = {}, {}
    def export(m0):
        stack = [m0]
        while stack:
            m = stack[-1]
            if m in exp_c: stack.pop(); continue
            pend = [d for d, priv in imports.get(m, ()) if not priv and d in imports and d not in exp_c]
            if pend: stack.extend(pend); continue
            c, n_ = own_c.get(m, 0), own_n.get(m, 0)
            for d, priv in imports.get(m, ()):
                if not priv and d in exp_c: c |= exp_c[d]; n_ |= exp_n[d]
            exp_c[m], exp_n[m] = c, n_; stack.pop()
    vis_c, vis_n = {}, {}
    for m in imports:
        export(m)
        c, n_ = own_c.get(m, 0), own_n.get(m, 0)
        for d, priv in imports[m]:
            if d in imports:
                export(d); c |= exp_c[d]; n_ |= exp_n[d]
        vis_c[m], vis_n[m] = c, n_
    return cid, nid, vis_c, vis_n

G = {}
def work(mod):
    project, src, out = G['project'], G['src'], G['out']
    text = open(f'{src}/{mod}.lean', encoding='utf-8').read()
    ip = f'{WORK}/data/ileans/{project}/{mod}.ilean'
    il = json.load(open(ip)) if os.path.exists(ip) else {'references': {}}
    noil = [] if os.path.exists(ip) else [('no-ilean', 0, '', '')]
    fr = FileRenamer(G['namer'], G['ns'], G['consts'], G['modmap'], G['structs'], G['affected'],
                     G['ext'], G['extns'], G['projnew'], G['nsnew'], G['danger'])
    dm = mod.replace('/', '.')
    fr.cid, fr.nid = G['cid'], G['nid']; fr.cmask, fr.nmask = G['vis_c'].get(dm), G['vis_n'].get(dm)
    fr.privdefs = G['privdefs']; fr.relayout = G['relayout']; fr.kept_last = G['kept']
    fr.gfield = G.get('gfield'); fr.nsnew_old = G.get('nsnew_old') or {}; fr.tags = G.get('tags') or {}
    new, covered, log = fr.run(text, il, mod.replace('/', '.'))
    if G.get('collect'): return mod, fr.out_field
    aud = audit(text, covered, G['affected']) if G['audit'] else []
    if out:
        newmod = G['modmap'].get(mod.replace('/', '.'), mod.replace('/', '.')).replace('.', '/')
        op = f'{out}/{newmod}.lean'; os.makedirs(os.path.dirname(op), exist_ok=True)
        open(op, 'w', encoding='utf-8').write(new)
    return mod, new != text, log + noil, aud, (fr.out_edits if G.get('record') else None)

if __name__ == '__main__':
    project, mapfile, out = sys.argv[1:4]
    t0 = time.time()
    mp_ = pickle.load(open(mapfile, 'rb'))
    pre = {k: (v[0] if isinstance(v, tuple) else v) for k, v in mp_['pre'].items()}; word = mp_['word']
    namer, ns, need, toparent, consts, structs = build_namer(project, pre, word)
    src = f'{SRC}/projects/{PD[project]}/src'
    mods = sorted(os.path.relpath(f, src)[:-5] for f in glob.glob(src + '/**/*.lean', recursive=True))
    code2word, ev = load_ids()
    affected = {k.rpartition('.')[2] for k in pre if k.rpartition('.')[2] in ev} | set(word)
    affected |= {'to' + w for w in namer.struct_last if any(namer.last(c) != w for c in namer.struct_last[w])}
    ext, extns = mathlib_names()
    projnew = {namer.rename(c): c for c in consts}
    kept = frozenset(c.rpartition('.')[2] for c in consts if c.rpartition('.')[2] in affected and namer.last(c) == c.rpartition('.')[2])
    names_, defs_, ns_ = project_index(project)
    cid, nid, vis_c, vis_n = visibility(project, names_, defs_, ns_)
    privdefs = collections.defaultdict(list)
    for n, (m_, rng) in defs_.items(): privdefs[m_.replace('/', '.')].append(n)
    ns = set(ns) | set(nid)
    # modules whose continuation lines are kept aligned (data/relayout.txt: original module ids, found by builds)
    rl = set()
    if os.path.exists(WORK + '/data/relayout.txt'):
        want = {l.split()[0] for l in open(WORK + '/data/relayout.txt') if l.strip() and not l.startswith('#')}
        T = pickle.load(open(WORK + '/data/modtable.pkl', 'rb'))['tab']
        rl = {T[o]['paths'][project] for o in want if o in T and project in T[o]['paths']}
    G.update(cid=cid, nid=nid, vis_c=vis_c, vis_n=vis_n, privdefs=dict(privdefs), relayout=frozenset(rl), kept=kept)
    nsnew = set()
    for n in projnew:
        ps = n.split('.')
        for i in range(1, len(ps)): nsnew.add('.'.join(ps[:i]))
    danger = {v for k, v in pre.items() if v != k.rpartition('.')[2]} | {v for k, v in word.items() if v != k}
    danger |= {'to' + namer.last(c) for w, cs in namer.struct_last.items() for c in cs if namer.last(c) != w}
    # case tags: last words of renamed structure fields and constructors (the only renamed things a tag can name)
    Mk = load_master(); tg = collections.defaultdict(set)
    for k_, v_ in pre.items():
        par_ = Mk.get(k_.rpartition('.')[0])
        if k_ not in Mk and par_ is not None and par_['kind'] in ('structure', 'class', 'inductive'): tg[k_.rpartition('.')[2]].add(v_)
    tags = {w_: next(iter(v_)) for w_, v_ in tg.items() if len(v_) == 1}
    # ... unless some field or constructor with the same last word keeps its name: then a tag could be either
    for c_ in consts:
        w_ = c_.rpartition('.')[2]
        if w_ in tags and c_ not in pre and c_ not in Mk:
            par_ = Mk.get(c_.rpartition('.')[0])
            if par_ is not None and par_['kind'] in ('structure', 'class', 'inductive'): del tags[w_]
    del Mk
    nsnew_old = {}
    for n_old in ns:
        nsnew_old.setdefault('.'.join(namer.parts(n_old)), n_old)
    G.update(ext=ext, extns=extns, projnew=projnew, nsnew=frozenset(nsnew), danger=frozenset(danger), nsnew_old=nsnew_old, tags=tags)
    G.update(project=project, src=src, out=None if out == '-' else out, namer=namer, ns=ns, consts=consts, structs=structs,
             modmap=mp_.get('modmap', {}).get(project, {}), affected=affected, audit='--audit' in sys.argv,
             record=(f'{WORK}/data/occ/{project}.jsonl.gz' if '--record' in sys.argv else None))
    # project-wide record of what each written field access x.f resolves to (independent of the name map; cached)
    gp = f'{WORK}/data/gfield-{project}.pkl'
    if os.path.exists(gp): gfield = pickle.load(open(gp, 'rb'))
    else:
        G['collect'] = True; keep_out = G['out']; G['out'] = None
        with mp.Pool(28) as pool: got = pool.map(work, mods, chunksize=40)
        gfield = collections.defaultdict(collections.Counter)
        for _, of in got:
            for w, c in (of or {}).items(): gfield[w].update(c)
        gfield = {w: dict(c) for w, c in gfield.items()}; pickle.dump(gfield, open(gp, 'wb'))
        G['collect'] = False; G['out'] = keep_out
    G['gfield'] = gfield
    with mp.Pool(28) as pool: res = pool.map(work, mods, chunksize=40)
    changed = sum(1 for r in res if r[1]); logs = collections.Counter(); aud = []
    examples = collections.defaultdict(list)
    if G.get('record'):
        import gzip
        with gzip.open(G['record'], 'wt', encoding='utf-8') as f:
            for mod, ch, log, a, rec in sorted(res, key=lambda x: x[0]):
                m_ = mod.replace('/', '.'); n_ = G['modmap'].get(m_, m_)
                if rec or n_ != m_: f.write(json.dumps([m_, n_, {str(k): v for k, v in sorted((rec or {}).items())}], ensure_ascii=False, separators=(',', ':')) + '\n')
    res = [x[:4] for x in res]
    for mod, ch, log, a in res:
        for l in log:
            logs[l[0]] += 1
            if len(examples[l[0]]) < 6: examples[l[0]].append((mod,) + tuple(l[1:]))
        aud += [(mod,) + x for x in a]
    print(f'{project}: {len(mods)} files, {changed} changed, {time.time()-t0:.0f}s; ambiguous parent projections needed {len(need)}, resolved {len(toparent)}')
    print('log:', dict(logs))
    for k, v in examples.items():
        if k in ('open-private', 'fallback', 'fallback-ns', 'qualified', 'qualified-mathlib') and '--verbose' not in sys.argv: continue
        print(' ', k)
        for e in v: print('     ', e)
    if G['audit']:
        print('uncovered tokens with an affected word:', len(aud))
        pickle.dump(aud, open(f'{WORK}/data/audit-{project}.pkl', 'wb'))
