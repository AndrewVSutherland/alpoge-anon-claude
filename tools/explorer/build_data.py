#!/usr/bin/env python3
"""Build the explorer's data for one project of the Alpöge–Anonymous–Claude proofs.

Inputs:  the original sources of the project (with their coded names), the .ilean files of its build, the
output of tools/Extract.lean on that build, and the readable edition's renaming (names/*.tsv).
Everything is computed on the original files, whose build it describes; at output, names, paths,
text and columns are carried over to the readable edition (tools/readable.py), and every file is
checked against the edition's own copy.
Outputs: the project graph (--graph), <out>/ext.json.gz, and <srcout>/<h:2>/<h>.json.gz, one per distinct
file content (h: a hash of the payload, so files identical in several projects are stored once).

Nodes are top-level declarations (one per source command that creates constants).  A dependency
A -> B is recorded when the kernel term of some constant of A refers to a constant of B, with
compiler-generated auxiliaries (`_proof_1`, `match_1`, ...) inlined.  Flags on an edge:
  1  B occurs in the statement (type) of A
  2  B occurs in the body (value / proof) of A
  4  B is cited by name in A's source (from the .ilean reference data)
"""
import argparse, bisect, gzip, hashlib, json, os, re, sys
from readable import Edition, LineMap, _table


class IdentityEdition:
    """For sources that are already readable: names, modules and text pass through unchanged; the evidence for a
    name is looked up by its readable spelling (when that spelling has one meaning in the identifier map)."""
    def __init__(self, names_dir, project=None, orig_tsv=None):
        self.orig, self.orig_mod = {}, {}
        if orig_tsv:
            for l in open(orig_tsv, encoding='utf-8'):
                k, r, n = l.rstrip('\n').split('\t')
                (self.orig if k == 'c' else self.orig_mod)[r] = n
        self.ed = Edition(names_dir, project) if project else None
        ev = {}
        for r in _table(os.path.join(names_dir, 'identifiers.tsv')):
            k = r.get('readable') or r.get('new') or ''
            e = r.get('evidence') or ''
            ev[k] = e if ev.get(k, e) == e else None
        self.evidence = {k: v for k, v in ev.items() if v}
    def module(self, m): return m
    def name(self, n, module=''): return n
    def name_evidence(self, n):
        if self.ed and n in self.orig: return self.ed.name_evidence(self.orig[n])
        return self.evidence.get(n.rsplit('.', 1)[-1])
    def original(self, n): return self.orig.get(n, n)
    def original_module(self, m): return self.orig_mod.get(m, m)
    def file(self, module, text):
        return text, [[] for _ in text.split('\n')]
from metrics import metrics
from collections import defaultdict

ROOTS = ('P', 'Q', 'R', 'Statements', 'Main')
PRIV = re.compile(r'^_private\.(.*?)\.0\.(.*)$')
AUXC = re.compile(r"^(_.*|match_\d+(_\d+)*|proof_\d+(_\d+)*)$")
KEYWORDS = ('theorem', 'lemma', 'def', 'abbrev', 'instance', 'structure', 'class', 'inductive',
            'alias', 'opaque', 'axiom', 'example', 'irreducible_def', 'notation', 'macro', 'syntax',
            'infixl', 'infixr', 'infix', 'prefix', 'postfix', 'elab', 'declare_syntax_cat',
            'scoped', 'local', 'attribute', 'deriving', 'initialize')
MODIFIERS = ('private', 'protected', 'noncomputable', 'unsafe', 'partial', 'nonrec', 'public', 'meta')


_canon_dirs = None
def canonical_path(a, rpath):
    """The repository path of the first project (in order) whose copy of the file is identical to this project's, so
    that a file shared by several projects has one source payload."""
    global _canon_dirs
    pdir = os.path.dirname(os.path.abspath(a.orig)); here = os.path.basename(os.path.abspath(a.orig))
    if _canon_dirs is None: _canon_dirs = sorted(d for d in os.listdir(pdir) if os.path.isdir(os.path.join(pdir, d)))
    mine = open(os.path.join(pdir, here, 'src', rpath + '.lean'), 'rb').read()
    for d in _canon_dirs:
        p = os.path.join(pdir, d, 'src', rpath + '.lean')
        if d == here or (os.path.exists(p) and open(p, 'rb').read() == mine):
            return f'{os.path.dirname(a.repo_path)}/{d}/src/{rpath}.lean'
    return f'{a.repo_path}/src/{rpath}.lean'


def user_name(n):
    m = PRIV.match(n)
    return m.group(2) if m else n


def split_name(n):
    """Split a Lean name into components, respecting «...»."""
    out, cur, q = [], '', False
    for ch in n:
        if ch == '«': q = True; cur += ch
        elif ch == '»': q = False; cur += ch
        elif ch == '.' and not q: out.append(cur); cur = ''
        else: cur += ch
    out.append(cur)
    return out


def is_transparent(n):
    return any(AUXC.match(c) for c in split_name(user_name(n)))


def jdump(obj, path):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    data = json.dumps(obj, ensure_ascii=False, separators=(',', ':')).encode()
    with open(path, 'wb') as f:
        f.write(gzip.compress(data, 9, mtime=0))
    return len(data)


def scan_decl(lines, l0, l1):
    """Find the keyword of a declaration and where its body starts.
    lines: list of source lines (0-based list); l0, l1: 1-based inclusive line range.
    Returns (kind, kwline, bodyline, bodycol) with 1-based lines, 0-based UTF-16-agnostic cols
    (columns are Python string indices; converted by the caller)."""
    text = '\n'.join(lines[l0 - 1:l1])
    n = len(text)
    i = 0
    kind = None
    kwpos = None
    depth = 0
    body = None
    ident = re.compile(r"[A-Za-z_ -￿][A-Za-z0-9_'!?\. -￿]*")
    opener, closer = '([{⟨⦃⟦', ')]}⟩⦄⟧'
    while i < n:
        c = text[i]
        if text.startswith('--', i):
            j = text.find('\n', i); i = n if j < 0 else j; continue
        if text.startswith('/-', i):
            d, i = 1, i + 2
            while i < n and d:
                if text.startswith('/-', i): d += 1; i += 2
                elif text.startswith('-/', i): d -= 1; i += 2
                else: i += 1
            continue
        if c == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == '\\' else 1
            i += 1; continue
        if c == '@' and text.startswith('@[', i) and kind is None:
            d, i = 1, i + 2
            while i < n and d:
                if text[i] == '[': d += 1
                elif text[i] == ']': d -= 1
                i += 1
            continue
        if c in opener: depth += 1; i += 1; continue
        if c in closer: depth = max(0, depth - 1); i += 1; continue
        m = ident.match(text, i)
        if m:
            w = m.group(0)
            if kind is None:
                if w in KEYWORDS and w not in ('scoped', 'local'):
                    kind, kwpos = w, i
                # modifiers, `open .. in`, `set_option .. in` etc. are skipped
            elif depth == 0 and w == 'where' and kind in ('instance', 'def', 'abbrev', 'theorem', 'lemma'):
                body = i; break
            i = m.end(); continue
        if kind is not None and depth == 0:
            if text.startswith(':=', i):
                body = i; break
            if c == '|' and kind in ('def', 'theorem', 'lemma', 'abbrev', 'instance') and text[:i].rstrip(' ').endswith('\n'):
                body = i; break
        i += 1

    def pos(off):
        pre = text[:off]
        ln = pre.count('\n')
        col = off - (pre.rfind('\n') + 1)
        return l0 + ln, col
    kw = pos(kwpos)[0] if kwpos is not None else l0
    if body is None or kind in ('structure', 'class', 'inductive'):
        return kind, kw, 0, 0
    bl, bc = pos(body)
    return kind, kw, bl, bc


def u16(s):
    return len(s.encode('utf-16-le')) // 2


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--project', required=True, help='e.g. project-11')
    ap.add_argument('--orig', required=True, help='original project directory (contains src/)')
    ap.add_argument('--build', required=True, help='built Lake project (for .ilean files)')
    ap.add_argument('--extract', required=True, help='output of Extract.lean')
    ap.add_argument('--names', required=True, help="the readable edition's names/ directory")
    ap.add_argument('--readable', required=True, help='the readable edition of this project (contains src/)')
    ap.add_argument('--targets', required=True, help='TSV: proof file, challenge module, module, theorems, statements')
    ap.add_argument('--out', required=True, help='data directory of the project')
    ap.add_argument('--graph', required=True, help='where to write the project graph (input of build_views.py)')
    ap.add_argument('--srcout', required=True, help='shared directory of source payloads')
    ap.add_argument('--label', help='name of this data set when it is one of several of the project (default: the project)')
    ap.add_argument('--release', help='the released (unedited) project directory: files that differ from it are '
                    'edits made after the release, shown as such; their readable text is the renaming of the edit')
    ap.add_argument('--identity', action='store_true', help='the sources are already readable (the published tree): '
                    'no renaming; --readable is not used; files listed in --edited are marked as edited')
    ap.add_argument('--repo-path', help='with --identity: the project directory relative to the repository root '
                    '(e.g. projects/11-abc-roth-subspace-class-groups); source payloads then name the file instead of '
                    'carrying its text, and the explorer reads the text from the repository')
    ap.add_argument('--orig-names', help='with --identity: TSV of orig_names.py (the release name of each name)')
    ap.add_argument('--edited', help='with --identity: file of module names (one per line) edited after the release')
    a = ap.parse_args()
    ed = IdentityEdition(a.names, a.project, a.orig_names) if a.identity else Edition(a.names, a.project)
    edited_set = set(open(a.edited).read().split()) if a.identity and a.edited else set()
    libdir = os.path.join(a.build, '.lake', 'build', 'lib', 'lean')

    # ---------------------------------------------------------------- sources (built modules only)
    srcdir = os.path.join(a.orig, 'src')
    files = []      # dicts
    fidx = {}       # module name -> index
    unbuilt = []
    allsrc = []
    for root, dirs, fs in os.walk(srcdir):
        for f in fs:
            if not f.endswith('.lean'): continue
            rel = os.path.relpath(os.path.join(root, f), srcdir)[:-5]
            allsrc.append(rel)
    allsrc.sort(key=lambda rel: ed.module(rel.replace(os.sep, '.')))
    for rel in allsrc:
        mod = rel.replace(os.sep, '.')
        if not os.path.exists(os.path.join(libdir, rel + '.ilean')):
            unbuilt.append(ed.module(mod).replace('.', '/')); continue
        text = open(os.path.join(srcdir, rel + '.lean'), encoding='utf-8').read()
        new, spans = ed.file(mod, text)
        rpath = ed.module(mod).replace('.', '/')
        want = new if a.identity else open(os.path.join(a.readable, 'src', rpath + '.lean'), encoding='utf-8').read()
        edited = mod in edited_set
        if new != want:
            rel_f = os.path.join(a.release, 'src', rel + '.lean') if a.release else None
            if rel_f and os.path.exists(rel_f) and open(rel_f, encoding='utf-8').read() != text:
                edited = True
            else: sys.exit(f'renaming of {mod} does not reproduce {rpath}.lean')
        lines = text.split('\n'); rlines = new.split('\n')
        if lines and lines[-1] == '': lines.pop(); rlines.pop(); spans.pop()
        imps = [m.group(1) for m in (re.match(r'\s*(?:public\s+)?import\s+(?:all\s+)?(\S+)', l) for l in lines) if m]
        fidx[mod] = len(files)
        files.append(dict(mod=mod, path=rel, rpath=rpath, lines=lines, rlines=rlines, spans=spans, imports=imps, edited=edited))
    print(f'{len(files)} built files, {sum(len(f["lines"]) for f in files)} lines; {len(unbuilt)} files not built',
          file=sys.stderr)

    # ---------------------------------------------------------------- extraction
    consts = []
    names = None
    ext_raw = []
    modnames = None
    with open(a.extract, encoding='utf-8') as fh:
        for line in fh:
            o = json.loads(line)
            if 'names' in o: names = o['names']
            elif 'modules' in o: modnames = o['modules']
            elif 'ext' in o: ext_raw = o['ext']
            else: consts.append(o)
    cinfo = {}       # name id -> const record
    for c in consts: cinfo[c['i']] = c
    transparent = {i for i in cinfo if is_transparent(names[i])}
    print(f'{len(consts)} project constants ({len(transparent)} auxiliary), {len(names)} names', file=sys.stderr)

    # ---------------------------------------------------------------- nodes
    extkind0 = {e[0] for e in ext_raw}
    bymod = defaultdict(list)
    for c in consts: bymod[c['m']].append(c)
    nodes = []           # dicts
    owner = {}           # const id -> node index
    for mod, cs in bymod.items():
        if mod not in fidx:
            print('warning: module without source', mod, file=sys.stderr); continue
        fi = fidx[mod]
        lines = files[fi]['lines']
        ranged = [c for c in cs if 'r' in c]
        ranged.sort(key=lambda c: (c['r'][0], c['r'][1], -c['r'][2], -c['r'][3]))
        tops = []        # [range, [consts]]
        for c in ranged:
            r = c['r']
            if tops:
                t = tops[-1][0]
                if (r[0], r[1]) >= (t[0], t[1]) and (r[2], r[3]) <= (t[2], t[3]):
                    tops[-1][1].append(c); continue
            tops.append([r, [c]])
        for r, members in tops:
            def score(c):
                nm = user_name(names[c['i']])
                s = c.get('s', r)
                seltext = lines[s[0] - 1][s[1]:s[3]] if s[0] == s[2] and s[0] - 1 < len(lines) else ''
                return (c['r'] != r, c['i'] in transparent, c['k'] in ('ctor', 'rec'),
                        not (seltext and (nm == seltext or nm.endswith('.' + seltext))), len(nm))
            prim = min(members, key=score)
            ni = len(nodes)
            kind, kwl, bl, bc = scan_decl(lines, r[0], r[2])
            if kind in (None, 'deriving', 'attribute', 'notation', 'macro', 'syntax', 'infixl', 'infixr',
                        'infix', 'prefix', 'postfix', 'elab', 'declare_syntax_cat', 'initialize'):
                kind = 'instance' if 'inst' in prim.get('f', []) else \
                    {'thm': 'lemma', 'def': 'def', 'structure': 'structure', 'class': 'class',
                     'inductive': 'inductive', 'opaque': 'opaque', 'axiom': 'axiom'}.get(prim['k'], prim['k'])
            if bl:
                bc = u16(lines[bl - 1][:bc])
            s = prim.get('s', r)
            nodes.append(dict(name=user_name(names[prim['i']]), full=names[prim['i']], file=fi,
                              l0=r[0], l1=r[2], sl=s[0], kw=kwl, bl=bl, bc=bc, kind=kind,
                              thm=prim['k'] == 'thm', flags=prim.get('f', []), prim=prim['i'],
                              members=[]))
            for c in members:
                owner[c['i']] = ni
    # constants without a range: walk up the name
    # (equation lemmas such as `foo.eq_1` are created in the module that first needs them, which
    # may differ from the module of `foo`, and `foo` may be a Mathlib constant: then references
    # to the lemma count as references to `foo`)
    byname = {names[c['i']]: c['i'] for c in consts}
    anyname = {n: i for i, n in enumerate(names)}
    alias = {}           # const id -> external const id standing for it
    orphans = 0
    for c in consts:
        if c['i'] in owner: continue
        comps = split_name(names[c['i']])
        while len(comps) > 1:
            comps.pop()
            pn = '.'.join(comps)
            p = byname.get(pn)
            if p is not None and p in owner:
                owner[c['i']] = owner[p]; break
            q = anyname.get(pn)
            if p is None and q is not None and q in extkind0:
                alias[c['i']] = q; break
        else:
            if c['i'] not in transparent:
                orphans += 1
                if orphans <= 20: print('orphan constant', names[c['i']], c['m'], file=sys.stderr)
    transparent |= {c['i'] for c in consts if c['i'] not in owner and c['i'] not in alias}
    for ci, ni in owner.items():
        if ci not in transparent: nodes[ni]['members'].append(ci)
    # order nodes by (file, line)
    order = sorted(range(len(nodes)), key=lambda i: (nodes[i]['file'], nodes[i]['l0'], nodes[i]['l1']))
    remap = {old: new for new, old in enumerate(order)}
    nodes = [nodes[i] for i in order]
    owner = {c: remap[n] for c, n in owner.items()}
    N = len(nodes)
    print(f'{N} declarations; {orphans} orphan constants', file=sys.stderr)

    # ---------------------------------------------------------------- dependencies
    memo = {}

    def expand(ci):
        """All non-auxiliary constants reachable from auxiliary constant ci (type and value)."""
        if ci in memo: return memo[ci]
        memo[ci] = frozenset()        # cycle guard
        c = cinfo.get(ci)
        res = set()
        if c is not None:
            for x in c['t'] + c['v']:
                if x in transparent: res |= expand(x)
                else: res.add(x)
        memo[ci] = frozenset(res)
        return memo[ci]

    def resolve(ids):
        res = set()
        for x in ids:
            if x in transparent: res |= expand(x)
            else: res.add(x)
        return {alias.get(x, x) for x in res}

    sys.setrecursionlimit(100000)
    extkind = {e[0]: e[1] for e in ext_raw}
    extmod = {e[0]: e[2] for e in ext_raw}
    dep_flags = [dict() for _ in range(N)]      # node -> {target: flags}
    ext_refs = [set() for _ in range(N)]
    for ni, nd in enumerate(nodes):
        sig, body = set(), set()
        for ci in nd['members']:
            c = cinfo[ci]
            sig |= resolve(c['t']); body |= resolve(c['v'])
        for src, fl in ((sig, 1), (body, 2)):
            for x in src:
                t = owner.get(x)
                if t is None:
                    if x not in cinfo: ext_refs[ni].add(x)
                    continue
                if t != ni:
                    dep_flags[ni][t] = dep_flags[ni].get(t, 0) | fl

    # ---------------------------------------------------------------- ilean: links, citations
    node_starts = defaultdict(list)       # file -> sorted list of (l0, l1, node)
    for ni, nd in enumerate(nodes): node_starts[nd['file']].append((nd['l0'], nd['l1'], ni))

    def node_at(fi, line):
        lst = node_starts.get(fi)
        if not lst: return None
        k = bisect.bisect_right(lst, (line, 1 << 30, 1 << 30)) - 1
        if k >= 0 and lst[k][0] <= line <= lst[k][1]: return lst[k][2]
        return None

    named = [0] * N          # places where a declaration is named in the source, outside its own lines
    mention_only = 0
    src_sizes = 0
    have_ilean = 0
    # readable names: of each declaration (by its first constant), and keys for links in the
    # shared source payloads (the readable full name, which is unique)
    def rname(ci):
        c = cinfo.get(ci)
        return ed.name(names[ci], c['m'] if c else '')
    for nd in nodes:
        nd['rfull'] = rname(nd['prim']); nd['rname'] = user_name(nd['rfull'])
    src_new = 0
    for fi, f in enumerate(files):
        p = os.path.join(libdir, f['path'] + '.ilean')
        links = []
        extl, extidx = [], {}
        tgl, tgidx = [], {}
        have_ilean += 1
        il = json.load(open(p, encoding='utf-8'))
        raw = []
        for key, val in il['references'].items():
            k = json.loads(key)
            if 'c' not in k: continue
            nm, tm = k['c']['n'], k['c']['m']
            cid = byname.get(nm)
            for u in val.get('usages') or []:
                if u[0] != u[2]: continue
                raw.append((u[0] + 1, u[1], u[3], cid, nm, tm))
        raw.sort(key=lambda x: (x[0], x[1], x[2] - x[1]))
        lastl, laste = -1, -1
        lmaps = {}
        def lmap(ln):
            m = lmaps.get(ln)
            if m is None: m = lmaps[ln] = LineMap(f['lines'][ln - 1], f['rlines'][ln - 1], f['spans'][ln - 1])
            return m
        for (ln, c0, c1, cid, nm, tm) in raw:
            if ln == lastl and c0 < laste: continue        # overlapping: keep the first
            if ln > len(f['lines']): continue
            lastl, laste = ln, c1
            src_node = node_at(fi, ln)
            m = lmap(ln); r0, r1 = m.u16(c0), m.u16(c1, end=True)
            if cid is not None and cid in owner:
                t = owner[cid]
                key2 = nodes[t]['rfull']
                if key2 not in tgidx: tgidx[key2] = len(tgl); tgl.append(key2)
                links += [ln, r0, r1, tgidx[key2]]
                if t != src_node: named[t] += 1
                if src_node is not None and t != src_node:
                    if t in dep_flags[src_node]: dep_flags[src_node][t] |= 4
                    else: mention_only += 1
            elif cid is None and tm.split('.')[0] not in ROOTS:
                key2 = (nm, tm)
                if key2 not in extidx:
                    extidx[key2] = len(extl); extl.append([nm, tm])
                links += [ln, r0, r1, -(extidx[key2] + 1)]
        body = dict(path=canonical_path(a, f['rpath'])) if a.repo_path else dict(text='\n'.join(f['rlines']))
        payload = json.dumps(dict(**body, links=links, tg=tgl, ext=extl),
                             ensure_ascii=False, separators=(',', ':')).encode()
        h = hashlib.sha256(payload).hexdigest()[:24]
        f['h'] = h
        dst = os.path.join(a.srcout, h[:2], h + '.json.gz')
        src_sizes += len(payload)
        if not os.path.exists(dst):
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            with open(dst + '.tmp', 'wb') as fh: fh.write(gzip.compress(payload, 9, mtime=0))
            os.replace(dst + '.tmp', dst); src_new += 1
        # the body column of declarations in this file, carried over to the readable text
        for _, _, ni in node_starts.get(fi, []):
            nd = nodes[ni]
            if nd['bl']: nd['bc'] = lmap(nd['bl']).u16(nd['bc'])
    print(f'{have_ilean} ilean files ({src_new} new source payloads); {mention_only} citations that are not kernel dependencies', file=sys.stderr)

    # ---------------------------------------------------------------- metrics
    # ---------------------------------------------------------------- metrics
    # roots: the theorems that prove the published statements (as in the verification's challenges)
    roots, rootinfo = [], []
    for line in open(a.targets, encoding='utf-8'):
        p = line.rstrip('\n').split('\t')
        if len(p) < 5: continue
        thms, stmts = p[3].split(), [x.strip() for x in p[4].split(' | ')]
        for k, t in enumerate(thms):
            ci = byname.get(t)
            if ci is None or ci not in owner: sys.exit(f'target theorem {t} of {p[0]} not found')
            ni = owner[ci]
            if ni in roots: continue
            roots.append(ni)
            rootinfo.append(dict(proof=p[0], module=ed.module(p[2]), stmt=stmts[k] if len(stmts) == len(thms) else p[4]))
    deps = [sorted(d) for d in dep_flags]
    loc = [nd['l1'] - nd['l0'] + 1 for nd in nodes]
    M = metrics(N, deps, loc, roots)
    cone, cone_loc, tusers, used, height, depth = M['cone'], M['coneLoc'], M['tusers'], M['used'], M['height'], M['depth']
    idom, excl, excl_loc = M['idom'], M['excl'], M['exclLoc']

    # ---------------------------------------------------------------- output
    kinds = sorted({nd['kind'] for nd in nodes})
    kidx = {k: i for i, k in enumerate(kinds)}
    FLAG = {'inst': 1, 'private': 2, 'noncomputable': 4, 'reducible': 8, 'irreducible': 16, 'protected': 32, 'simp': 64}
    for nd in nodes:         # tagged `simp` where it is declared (attributes before the keyword)
        head = '\n'.join(files[nd['file']]['lines'][nd['l0'] - 1:nd['kw']])
        if re.search(r'@\[[^\]]*\bsimp\b', head): nd['flags'] = nd['flags'] + ['simp']
    ext_ids = sorted({x for s in ext_refs for x in s})
    exti = {x: i for i, x in enumerate(ext_ids)}
    extmods = sorted({modnames[extmod[x]] for x in ext_ids if x in extmod})
    emi = {m: i for i, m in enumerate(extmods)}
    KCH = {'thm': 't', 'def': 'd', 'axiom': 'a', 'opaque': 'o', 'quot': 'q', 'structure': 's',
           'class': 'c', 'inductive': 'i', 'ctor': 'k', 'rec': 'r'}
    EVS = sorted({e for e in (ed.name_evidence(names[nd['prim']]) for nd in nodes) if e})
    evi = {e: i for i, e in enumerate(EVS)}
    graph = dict(
        project=a.label or a.project, kinds=kinds, evidence=EVS, unbuilt=unbuilt,
        files=[dict(path=f['rpath'], orig=ed.original_module(f['mod']) if a.identity else f['mod'], lines=len(f['lines']),
                    imports=[fidx[m] for m in f['imports'] if m in fidx], h=f['h'], **({'e': 1} if f['edited'] else {})) for f in files],
        roots=roots, rootInfo=rootinfo,
        name=[nd['rname'] for nd in nodes],
        priv={i: nd['rfull'] for i, nd in enumerate(nodes) if nd['rfull'] != nd['rname']},
        orig=[user_name(ed.original(names[nd['prim']]) if a.identity else names[nd['prim']]) for nd in nodes],
        ev=[evi.get(ed.name_evidence(names[nd['prim']]), -1) for nd in nodes],
        file=[nd['file'] for nd in nodes],
        l0=[nd['l0'] for nd in nodes], l1=[nd['l1'] for nd in nodes],
        sl=[nd['sl'] for nd in nodes], kw=[nd['kw'] for nd in nodes],
        bl=[nd['bl'] for nd in nodes], bc=[nd['bc'] for nd in nodes],
        kind=[kidx[nd['kind']] for nd in nodes],
        thm=[int(nd['thm']) for nd in nodes],
        flags=[sum(FLAG.get(x, 0) for x in nd['flags']) for nd in nodes],
        deps=[[x for t in deps[i] for x in (t, dep_flags[i][t])] for i in range(N)],
        cone=cone, coneLoc=cone_loc, tusers=tusers, used=used, named=named, height=height, depth=depth,
        idom=idom, excl=excl, exclLoc=excl_loc,
        extN=[len(s) for s in ext_refs],
        extT=[sum(1 for x in s if extkind.get(x) == 'thm') for s in ext_refs],
    )
    gsz = jdump(graph, a.graph)
    extdata = dict(
        names=[names[x] for x in ext_ids],
        kinds=''.join(KCH.get(extkind.get(x, ''), '?') for x in ext_ids),
        mods=extmods, mod=[emi.get(modnames[extmod[x]], -1) if x in extmod else -1 for x in ext_ids],
        refs=[sorted(exti[x] for x in s) for s in ext_refs])
    esz = jdump(extdata, os.path.join(a.out, 'ext.json.gz'))
    ne = sum(len(d) for d in deps)
    print(f'{N} nodes, {ne} edges ({sum(1 for d in dep_flags for f in d.values() if f & 4)} cited); '
          f'{sum(used)} used by Main; graph {gsz/1e6:.1f} MB, ext {esz/1e6:.1f} MB, src {src_sizes/1e6:.1f} MB raw',
          file=sys.stderr)
    kc = defaultdict(int)
    for nd in nodes: kc[nd['kind']] += 1
    print(dict(kc), file=sys.stderr)


if __name__ == '__main__':
    main()
