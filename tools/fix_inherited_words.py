#!/usr/bin/env python3
"""Rename the declarations that inherited a word read off another declaration with the same release code.

The release codes each component of a name separately, so declarations in different namespaces whose last components
were spelled alike share a code (`w351061.w588642`, the relative abc inequality, and `w439130.E.w541061.w588642`, an
unrelated abbreviation). The readable edition gives every code one word, used wherever the code occurs
(names/identifiers.tsv).
Where that word was taken from one particular declaration (evidence `reviewed definition`, `published theorem type`,
`published target`, and a few `signature` words that name a statement), every other declaration that shares the code
carries the same word: `abc_and_logarithmicRadicalBound` names the abc theorem once and valuation subrings
{a | w a ≤ 1} eight times. The final renaming (step 4) changed only the names in names/renames.tsv, so the other
carriers kept the word.

The new names are the rows of names/renames.tsv whose basis is `Inherited word replaced`. For each, the declaration,
namespace or field is found under its current name (the parent of `qualified_name`, then the dictionary's word for the
last code of `release_name`), every occurrence of it in projects/ is renamed, and the replacement is added to the
project's record in names/occurrences/, so that tools/check_final.py still reproduces projects/ from the release.

There is no build here, so occurrences are resolved from the explorer's dependency graphs
(explorer/data/views/*/graph.json.gz): an occurrence of the word inside a declaration's lines refers to the constant
with that word that the declaration depends on, is, or lies under; when there are several, the written qualification and
the enclosing namespaces decide, as Lean's name resolution would. `namespace`, `end` and `open` lines are resolved from
the enclosing namespaces. The graphs do not record what lines outside declarations name (`open A (b)`, `export`,
`attribute`, `example`), and Lean checks those names too, so every other file is read for such lines.
Comments and strings are left alone. Every occurrence of an affected word in a file that is
changed or that no proof imports (names/unimported-files.tsv) must be resolved, or nothing is written.

The layout rule of tools/final/rename.py is kept: when a name before `by` or `calc` on a line gets longer, the later
lines that continue that block and start at or right of its first tactic are moved right by as much.

usage: fix_inherited_words.py <repository root> [--files] [--write] [--review] [--fixes TABLE]
  --files  print the files of projects/ that the run reads (for a sparse checkout) and stop; the files with a word on
           a line outside declarations are found by reading every file, so a sparse checkout lists only those it has
  --review also list every renamed occurrence that no dependency of its declaration backs (namespace, end, open,
           variable lines, and uses the graphs do not record)
  --write  write projects/ and names/occurrences/ (default: resolve, check and report only)
  --fixes  read the new names from TABLE (same columns as renames.tsv) instead of names/renames.tsv
"""
import sys, os, re, csv, json, gzip, collections

ROOT = sys.argv[1]
WRITE = '--write' in sys.argv
REVIEW = '--review' in sys.argv
FILES_ONLY = '--files' in sys.argv
BASIS = 'Inherited word replaced'
NAMES = os.path.join(ROOT, 'names'); PROJ = os.path.join(ROOT, 'projects'); VIEWS = os.path.join(ROOT, 'explorer', 'data', 'views')
sys.path.insert(0, os.path.join(ROOT, 'tools'))

PMAP = dict(l.rstrip('\n').split('\t') for l in open(os.path.join(ROOT, 'tools', 'projects.tsv'), encoding='utf-8'))
DIR2P = {d: p for p, d in PMAP.items()}


def tsv(path):
    with open(path, encoding='utf-8', newline='') as f:
        return list(csv.DictReader(f, delimiter='\t', quoting=csv.QUOTE_NONE))


ident = {r['original']: r['readable'] for r in tsv(os.path.join(NAMES, 'identifiers.tsv'))}
FIXES = sys.argv[sys.argv.index('--fixes') + 1] if '--fixes' in sys.argv else os.path.join(NAMES, 'renames.tsv')
fixes = [r for r in tsv(FIXES) if r['basis'] == BASIS]
if not fixes: sys.exit('no rows with basis ' + BASIS)

# ---- the dependency graphs: per project, every constant with its file, lines, release name and dependencies
def clean(n):
    if n.startswith('_private.'):
        k = n.find('.0.')
        return n[k + 3:] if k >= 0 else n
    return n

decls = collections.defaultdict(dict)    # project -> name -> (path, l0, l1, orig, deps)
kinds = collections.defaultdict(dict)    # project -> name -> kind
for v in sorted(os.listdir(VIEWS)):
    g = os.path.join(VIEWS, v, 'graph.json.gz')
    if not os.path.exists(g): continue
    d = json.load(gzip.open(g, 'rt', encoding='utf-8'))
    p = d['project']; files = d['files']; priv = d.get('priv', {})
    names = [clean(priv.get(str(i), n)) for i, n in enumerate(d['name'])]
    for i, n in enumerate(names):
        if n in decls[p]: continue
        fi = d['file'][i]
        path = files[fi]['path'] if fi is not None and fi >= 0 else ''
        decls[p][n] = (path, d['l0'][i], d['l1'][i], d['orig'][i], [names[j] for j in d['deps'][i][0::2]])
        kinds[p][n] = d['kinds'][d['kind'][i]]

# ---- the renames: (project, current qualified name) -> new last word, for every project whose release name matches
def cur_name(r):
    par = r['qualified_name'].rsplit('.', 1)[0] if '.' in r['qualified_name'] else ''
    w = ident[r['release_name'].split('.')[-1]]
    return par, w

ren = {}                                   # (project, current name) -> (new name, word, new word)
words = set()
problems = []
want = {}
for r in fixes:
    par, w = cur_name(r)
    for cand in {w, w[:1].upper() + w[1:], w[:1].lower() + w[1:]}:
        want[((par + '.' if par else '') + cand, r['release_name'])] = r
        words.add(cand)
# every prefix of every constant, with the release name of the same prefix (where the two have as many components)
prefixes = collections.defaultdict(set)    # project -> prefixes
release_of = collections.defaultdict(lambda: collections.defaultdict(set))   # project -> prefix -> release prefixes
for p, dd in decls.items():
    for n, (path, l0, l1, orig, deps) in dd.items():
        cs = n.split('.'); oc = orig.split('.')
        for i in range(len(cs)):
            pre = '.'.join(cs[:i + 1]); prefixes[p].add(pre)
            if cs[i] in words and len(oc) == len(cs): release_of[p][pre].add('.'.join(oc[:i + 1]))
found = set()
for p in decls:
    for pre, rels in release_of[p].items():
        for rel in rels:
            r = want.get((pre, rel))
            if r:
                if len(rels) > 1: problems.append(('several release names', p, pre, ' '.join(sorted(rels))))
                ren[(p, pre)] = (r['qualified_name'], pre.split('.')[-1], r['name']); found.add(id(r))
problems += [('not found', r['release_name'], r['qualified_name']) for r in fixes if id(r) not in found]
words = {cur.split('.')[-1] for (p, cur) in ren}
if problems:
    for x in problems: print('ERROR', *x)
    sys.exit(1)

# collisions: the new name must not already be a constant or namespace in the project, nor be given twice
for (p, cur), (new, w, nw) in ren.items():
    if new in prefixes[p]: problems.append(('exists', p, cur, new))
cnt = collections.Counter((p, new) for (p, cur), (new, w, nw) in ren.items())
problems += [('given twice', p, new) for (p, new), c in cnt.items() if c > 1]
if problems:
    for x in problems: print('ERROR', *x)
    sys.exit(1)

def entities(name):
    """prefixes of a qualified name whose last component is an affected word"""
    cs = name.split('.')
    return ['.'.join(cs[:i + 1]) for i, c in enumerate(cs) if c in words]

# ---- which files: those that declare, or use, a renamed entity, and the files no proof imports
need = collections.defaultdict(set)        # project -> paths
for p, dd in decls.items():
    for n, (path, l0, l1, orig, deps) in dd.items():
        if not path: continue
        es = set(entities(n))
        for x in deps: es.update(entities(x))
        if any((p, e) in ren for e in es): need[p].add(path)
# structure fields and constructors are not constants of the graphs: a field or constructor spelled with an affected
# word is found in the source of every structure, class or inductive type that a declaration of these files depends
# on (or is), together with the structures those extend
TYPEKINDS = ('structure', 'class', 'inductive')
def types_of(p, names, _cache={}):
    out = set(); todo = [n for n in names]
    while todo:
        n = todo.pop()
        if n in out or n not in decls[p]: continue
        if kinds[p].get(n) in TYPEKINDS: out.add(n)
        if kinds[p].get(n) in TYPEKINDS or n in names:
            todo += [x for x in decls[p][n][4] if kinds[p].get(x) in TYPEKINDS and x not in out]
    return out
type_files = collections.defaultdict(set)
for p in need:
    for n, (path, l0, l1, orig, deps) in decls[p].items():
        if path in need[p]:
            for t in types_of(p, [n]): type_files[p].add(decls[p][t][0])
unimported = collections.defaultdict(set)
for r in tsv(os.path.join(NAMES, 'unimported-files.tsv')):
    f = r['file']
    if f.startswith('src/') and f.endswith('.lean'): unimported[DIR2P[r['project']]].add(f[4:-5])

# ---- lexing: comments and strings are masked; identifiers are dotted chains of names
NAMECH = r"[^\W\d][\w'!?]*|«[^»]*»"
CHAIN = re.compile(r"(?<![\w'!?«»])@?(?:%s)(?:\.(?:%s))*" % (NAMECH, NAMECH))

def mask(text):
    """the text with comments and string literals replaced by spaces (newlines kept)"""
    out = list(text); i = 0; n = len(text); depth = 0
    while i < n:
        if depth:
            if text.startswith('/-', i): depth += 1; out[i] = out[i + 1] = ' '; i += 2; continue
            if text.startswith('-/', i): depth -= 1; out[i] = out[i + 1] = ' '; i += 2; continue
            if text[i] != '\n': out[i] = ' '
            i += 1; continue
        c = text[i]
        if text.startswith('/-', i): depth = 1; out[i] = out[i + 1] = ' '; i += 2; continue
        if text.startswith('--', i):
            while i < n and text[i] != '\n': out[i] = ' '; i += 1
            continue
        if c == '"' and (i == 0 or text[i - 1] not in "'"):
            out[i] = ' '; i += 1
            while i < n and text[i] != '"':
                if text[i] == '\\': out[i] = ' '; i += 1
                if i < n and text[i] != '\n': out[i] = ' '
                i += 1
            if i < n: out[i] = ' '; i += 1
            continue
        if c == '«':                       # a quoted name is kept whole
            j = text.find('»', i)
            i = j + 1 if j > 0 else i + 1; continue
        i += 1
    return ''.join(out)

def split_chain(tok):
    out, cur, q = [], '', False
    for ch in tok:
        if ch == '«': q = True
        elif ch == '»': q = False
        if ch == '.' and not q: out.append(cur); cur = ''
        else: cur += ch
    out.append(cur)
    return out

NM = r"[^\W\d][\w'!?]*"
# a bare word that a binder introduces as a local name (then every bare use in that declaration may be the local)
B_TYPED = re.compile(r"[(\[{⦃]\s*(?:%s\s+)*$" % NM)                       # (a w : T) -- with `:` after
B_KEYWORD = re.compile(r"\b(?:fun|λ|intro|intros|rintro|∀|∃|∃!)\s+(?:(?:%s|_)\s+|[⟨(]\s*|(?:%s|_)\s*,\s*)*$" % (NM, NM))
B_PATTERN = re.compile(r"⟨(?:\s*(?:%s|_|⟨[^⟩]*⟩)\s*,)*\s*$" % NM)         # ⟨a, w -- with `,` or `⟩` after
B_PATTERN_CTX = re.compile(r"\b(?:obtain|rcases|rintro|with|fun|intro|match|cases)\b|\|")
B_HAVE = re.compile(r"\b(?:have|let|set|obtain|haveI|letI|replace|generalize|case|next)\s+$")
# a bare word written as a named argument or a structure field being given a value: neither is a constant reference
B_ASSIGN_BEFORE = re.compile(r"(?:^\s*|[({,]\s*|\bwith\s+)$")
HEADER = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped|local)\s+)*(?:def|theorem|lemma|abbrev|structure|class|instance|inductive|opaque|axiom|irreducible_def)\s+$")

def binder_kind(ml, a, b):
    """'local' if the bare word at ml[a:b] is introduced as a local name, 'assign' if it is a named argument or a
    field given a value, else None"""
    before, after = ml[:a], ml[b:]
    if HEADER.match(before): return None
    if re.match(r"\s*:=", after) and B_ASSIGN_BEFORE.search(before): return 'assign'
    if re.match(r"\s*:(?!=)", after) and B_TYPED.search(before): return 'local'
    if B_KEYWORD.search(before) or B_HAVE.search(before): return 'local'
    if re.match(r"\s*[,⟩]", after) and B_PATTERN.search(before) and B_PATTERN_CTX.search(before): return 'local'
    return None

OPEN_CMD = re.compile(r'^\s*open\b')
OPEN_LIST = re.compile(r'^\s*open\s+([^\s(]+)\s*\(')
FIELD_LINE = re.compile(r"^\s*(?:\|\s*|[(\[{⦃]\s*)?((?:[^\W\d][\w'!?]*\s+)*)([^\W\d][\w'!?]*)(?=\s|:|$)")

# ---- lines outside every declaration, in the other files: the graphs record what declarations use, not what an
# `open A (b)`, `export`, `attribute` or `example` line names, and Lean checks those names too. Every file on disk is
# read for them; in these files only such lines are resolved.
spans_of = collections.defaultdict(lambda: collections.defaultdict(list))   # project -> path -> [(l0, l1)]
for p, dd in decls.items():
    for n, (path, l0, l1, orig, deps) in dd.items():
        if path: spans_of[p][path].append((l0, l1))
outside = collections.defaultdict(dict)    # project -> path -> lines (0-based) outside every declaration, with a word
for p in sorted(decls):
    src = os.path.join(PROJ, PMAP[p], 'src')
    for root, dirs, fs in os.walk(src):
        dirs.sort()
        for f in sorted(fs):
            if not f.endswith('.lean'): continue
            path = os.path.relpath(os.path.join(root, f), src)[:-5].replace(os.sep, '/')
            if path in need[p] or path in unimported[p]: continue
            text = open(os.path.join(root, f), encoding='utf-8', newline='').read()
            if not any(w in text for w in words): continue
            sp = spans_of[p].get(path, [])
            lns = set()
            for ln, ml in enumerate(mask(text).split('\n')):
                if any(l0 - 1 <= ln <= l1 - 1 for l0, l1 in sp): continue
                if any(c in words for m in CHAIN.finditer(ml) for c in split_chain(m.group(0).lstrip('@'))): lns.add(ln)
            if lns: outside[p][path] = lns
if FILES_ONLY:
    for p in sorted(set(need) | set(unimported) | set(outside)):
        for path in sorted(need[p] | unimported[p] | type_files[p] | set(outside[p])):
            print(f'projects/{PMAP[p]}/src/{path}.lean')
    sys.exit(0)

def type_fields(p, t, _cache={}):
    """names declared on the lines of a structure, class or inductive type (fields, constructors), from its source"""
    key = (p, t)
    if key in _cache: return _cache[key]
    path, l0, l1 = decls[p][t][:3]
    fp = os.path.join(PROJ, PMAP[p], 'src', *path.split('/')) + '.lean'
    out = set()
    if not os.path.exists(fp): out = None
    else:
        ls = mask(open(fp, encoding='utf-8', newline='').read()).split('\n')
        for ln in range(max(l0, 1), min(l1, len(ls)) + 1):
            line = ls[ln - 1]
            if ln == l0 or re.match(r'^\s*(?:extends|deriving)\b', line): continue
            m = FIELD_LINE.match(line)
            if m and re.match(r"\s*(?::|\(|\{|\[|⦃|$|[^\W\d])", line[m.end(2):]):
                out.update(m.group(1).split()); out.add(m.group(2))
    if out is None: sys.exit(f'missing source of {t}: {fp}')
    _cache[key] = out
    return out

IMPORT = re.compile(r'^\s*(?:public\s+|meta\s+|private\s+)*import\b')
MODULE = re.compile(r'^(?:P|Q|R|Statements)\.')

NS = re.compile(r'^\s*(?:noncomputable\s+|private\s+|protected\s+)*(namespace|section|end|mutual)\b\s*([^\s]*)')

def scopes(lines):
    """for each line: the namespace components open before it, the open commands in force (namespaces as written),
    and for a `section`/`end` line whether it opens or closes a section (whose label is not a name)"""
    stack = []                              # entries: ('ns', [comps]) or ('sec', label)
    opens = [[]]
    res = []
    for ln, line in enumerate(lines):
        ns = [c for e in stack if e[0] == 'ns' for c in e[1]]
        sec = False
        m = NS.match(line)
        if m:
            kw, arg = m.group(1), m.group(2)
            if kw in ('section', 'mutual'): sec = True
            elif kw == 'end' and stack and stack[-1][0] == 'sec': sec = True
        res.append((ns, [o for lvl in opens for o in lvl], sec))
        if m:
            if kw == 'namespace': stack.append(('ns', split_chain(arg))); opens.append([])
            elif kw in ('section', 'mutual'): stack.append(('sec', arg)); opens.append([])
            elif kw == 'end' and stack: stack.pop(); opens.pop()
            continue
        mo = re.match(r'^\s*open\s+(.*)$', line)
        if mo and not re.search(r'\bin\b', mo.group(1)):
            for t in re.findall(r"[^\s()\[\]]+", re.sub(r'\([^)]*\)', ' ', mo.group(1))):
                if t not in ('scoped', 'hiding', 'renaming', 'private') and not t.startswith('→'): opens[-1].append(t)
    return res

def resolve(written, cands, ns, opens):
    """Lean's choice among candidate constants for a written name: innermost namespace first, then opened ones"""
    if written[0] == '_root_':
        w = '.'.join(written[1:]); return [c for c in cands if c == w]
    for k in range(len(ns), -1, -1):
        full = '.'.join(ns[:k] + written)
        hit = [c for c in cands if c == full]
        if hit: return hit
    hit = []
    for o in opens:
        oc = split_chain(o)
        for k in range(len(ns), -1, -1):
            full = '.'.join(ns[:k] + oc + written)
            hit += [c for c in cands if c == full]
    return sorted(set(hit))

def open_targets(written, ns, opens, spaces):
    """the namespaces that `open <written>` opens: the one found from the enclosing namespaces (innermost first) and
    every one found through an earlier `open` (Lean's resolveNamespace)"""
    out = []
    for k in range(len(ns), -1, -1):
        full = '.'.join(ns[:k] + written)
        if full in spaces: out.append(full); break
    for o in opens:
        for k in range(len(ns), -1, -1):
            full = '.'.join(ns[:k] + split_chain(o) + written)
            if full in spaces: out.append(full); break
    return sorted(set(out))

# ---- the occurrence records
def load_occ(p):
    path = os.path.join(NAMES, 'occurrences', p + '.jsonl.gz')
    entries = [json.loads(l) for l in gzip.open(path, 'rt', encoding='utf-8') if l.strip()]
    return path, entries

def apply(text, rec):                       # as in tools/check_final.py
    lines = text.split('\n')
    for k, v in rec.items():
        i = int(k); line = lines[i]; out = []; p = 0
        for j in range(1, len(v), 3):
            a, n, new = v[j], v[j + 1], v[j + 2]
            out.append(line[p:a]); out.append(new); p = a + n
        out.append(line[p:]); line = ''.join(out); sh = v[0]
        lines[i] = ' ' * sh + line if sh > 0 else line[-sh:] if sh < 0 else line
    return '\n'.join(lines)

def unapply_line(final, v, pad='\0'):
    """a line of the tree before step 4 that the record entry v turns into `final`, with the replaced spans
    written as `pad` characters (their old text is not needed), and the map from columns of `final` outside replaced
    spans to columns of that line, and for columns inside, (span index, offset)"""
    sh = v[0] if v else 0
    mid = final[sh:] if sh > 0 else ' ' * (-sh) + final
    spans = [(v[j], v[j + 1], v[j + 2]) for j in range(1, len(v), 3)] if v else []
    pre = []; p = 0; q = 0                  # p: column in mid, q: column in the line before step 4
    for a, n, new in spans:
        pre.append(mid[p:p + (a - q)]); p += a - q; q = a
        pre.append(pad * n); p += len(new); q += n
    pre.append(mid[p:])
    return ''.join(pre), sh, spans

def to_before(col, sh, spans):
    g = col - sh; off = 0                   # column in the line after the spans, before the shift
    for idx, (a, n, new) in enumerate(spans):
        s = a + off
        if g < s: break
        if g < s + len(new): return ('in', idx, g - s)
        off += len(new) - n
    return ('out', g - off)

# ---- occurrences decided by reading the source: (file, the line's text, the written name) -> 'keep', or the constant
# it refers to. Each was held back by a rule above: a field of a structure may have the same word, or a declaration
# uses two constants with the word and the term before the dot decides which.
DECISIONS = {
    # x.c where x's type decides: 𝓜 : IntermediateFieldBaseSubmoduleSum l, δ : W.CardSubMembershipCondition v M R
    ('P/Framework/DyadicCycleBound/EqualityGadgets/ScaleFlat',
     'show LatticeIndexCardCarrierCoordinate.submoduleInProof_278 cl (submoduleInProof_6 l) i _ = 1 ∨ 𝓜.RelativeInequalityAt _ (LatticeIndexCardCarrierCoordinate.submoduleInProof_278 cl (submoduleInProof_6 l) i _)',
     '𝓜.RelativeInequalityAt'): 'ArithmeticProofFramework.DyadicCycleBound.IntermediateFieldBaseSubmoduleSum.RelativeInequalityAt',
    ('P/IntegralShimuraModels/IntegralAffineCharts/ElimBound',
     "have t' : δ'.RelativeInequalityAt ((x.comp η).comp ι') (algebraicIndependentEqZero α y) := fun z => (A.pull d α k y t.zModIff _ _).1",
     "δ'.RelativeInequalityAt"): 'PureShimura.IntegralAffineCharts.DetIdentityAlgAlgebraicNumbersToData.CardSubMembershipCondition.RelativeInequalityAt',
    ('P/IntegralShimuraModels/IntegralAffineCharts/TransitionMap',
     'have pMemIdeal : ∀ x y, (∃ E, c.subringInProof_3 x y E) → δ.RelativeInequalityAt ((x.comp η).comp ι) y := fun x y ⟨E, u⟩ => by',
     'δ.RelativeInequalityAt'): 'PureShimura.IntegralAffineCharts.DetIdentityAlgAlgebraicNumbersToData.CardSubMembershipCondition.RelativeInequalityAt',
    # bare names applied inside the namespace that declares them (a structure in reach has a field of the same word)
    ('P/ShafarevichVarieties/ComputableHeightBounds/ComputableGc',
     'szpiroCount e.searchInProof (q.effectiveInProof_5 o e) hSearch_12 up la sumLeMul (hMonotoneIdentity_4 _ (fun _ _ => monotone_const) (trueGt o e hDetConditionIdentity',
     'szpiroCount'): 'ProjectiveVarieties.K.ProjectiveVarietiesCondition_3.szpiroCount',
    ('P/TranscendenceValuations/DescentWindows/DisjSumEquivMapOfInjective',
     'obtain ⟨L, _, _, _, φ, -⟩ := proveClosedDistanceConstraints K',
     'proveClosedDistanceConstraints'): 'EffectiveElimination.B.Z.proveClosedDistanceConstraints',
    # fields: the declaration of a field, and accesses of fields
    ('P/ShafarevichVarieties/RegularPluriforms/TangentTangentSmoothHypersurfaces',
     'szpiroConjectureSharpOverField : RingsProductRootAdaptData → NumberFieldFinrankCondition_154 → NumberFieldFinrankCondition_166 → BirationalCase.SzpiroImpl',
     'szpiroConjectureSharpOverField'): 'keep',
    ('P/ShafarevichVarieties/RegularPluriforms/TangentTangentSmoothHypersurfaces',
     'have argumentInProof_55 := q.szpiroConjectureSharpOverField o hAdapt_19 hAdapt_5',
     'q.szpiroConjectureSharpOverField'): 'keep',
    ('P/PadicFrobeniusMethod/FrobeniusDeformations/ExsCoprimeOneLeft',
     'obtain ⟨α, y, h, c, E, E\', o, o\', w⟩ := κ.psImpl.proveClosedDistanceConstraints L cp a₁ h₁ a₂ h₂ _ _ _ _ _ ((R.ev t ev v).2.1 ▸ this)',
     'κ.psImpl.proveClosedDistanceConstraints'): 'keep',
    ('P/PadicFrobeniusMethod/FrobeniusDeformations/ExsTriv',
     'obtain ⟨α, y, h, c, E, E\', o, o\', w⟩ := κ.psImpl.proveClosedDistanceConstraints L cp a₁ h₁ a₂ h₂ _ _ _ _ _ ((R.ev t ev v).2.1 ▸ this)',
     'κ.psImpl.proveClosedDistanceConstraints'): 'keep',
    # fields named on lines outside declarations: T : MvPolynomialGroupMapIdDualNumberData ρ in a `variable` line, and
    # the instance field of the structure AlgebraicNumbersMatrixIntermediate in an `attribute` line
    ('P/EffectiveFaltingsCosets/GroupSchemeLogForms/ChartAlgebraMapCondition',
     'T.RelativeInequalityAt (E.proj (σ b R x)) b x.1)',
     'T.RelativeInequalityAt'): 'keep',
    ('P/TranscendenceValuations/ProjectiveEndomorphisms/ValueGroupValuation',
     'attribute [instance] AlgebraicNumbersMatrixIntermediate.detIdentity_2 AlgebraicNumbersMatrixIntermediate.charPIsLocalRing AlgebraicNumbersMatrixIntermediate.proveClosedDistanceConstraints',
     'AlgebraicNumbersMatrixIntermediate.proveClosedDistanceConstraints'): 'keep',
}
used_decisions = set()

# ---- per project
report = collections.Counter(); unresolved = []; changed_files = {}; new_records = {}
for p in sorted(decls):
    files = sorted(need[p] | unimported[p] | set(outside[p]))
    if not files: continue
    by_file = collections.defaultdict(list)
    for n, (path, l0, l1, orig, deps) in decls[p].items():
        if path in need[p] or path in unimported[p] or path in outside[p]:
            ents = set(entities(n))
            for x in deps: ents.update(entities(x))
            by_file[path].append((l0, l1, ents, n))
    all_ents = set()
    for n in decls[p]: all_ents.update(entities(n))
    occ_path, entries = load_occ(p)
    by_final = {e[1]: i for i, e in enumerate(entries)}
    changed = False
    for path in files:
        fp = os.path.join(PROJ, PMAP[p], 'src', *path.split('/')) + '.lean'
        if not os.path.exists(fp):
            if path in need[p]: unresolved.append((p, path, 0, '', 'file missing')); continue
            else: continue
        text = open(fp, encoding='utf-8', newline='').read()
        lines = text.split('\n'); mlines = mask(text).split('\n')
        sc = scopes(mlines)
        edits = collections.defaultdict(list)          # line -> [(col, old, new)]
        ranges = by_file.get(path, [])
        # bare occurrences that look like a binder, a named argument or a field assignment: the word may be a local
        # name there, and then also in the rest of that declaration
        binders = []                                   # (line, word) of local names
        assigns = set()                                # (line, column) of named arguments and field values
        for ln, ml in enumerate(mlines):
            for w in words:
                for m in re.finditer(r"(?<![\w'!?.«@])%s(?![\w'!?»])" % re.escape(w), ml):
                    k = binder_kind(ml, m.start(), m.end())
                    if k == 'local': binders.append((ln, w))
                    elif k == 'assign': assigns.add((ln, m.start()))
        def shadow(ln, w):
            for (bl, bw) in binders:
                if bw != w: continue
                if bl == ln: return True
                for (l0, l1, e, n) in ranges:
                    if l0 - 1 <= bl <= l1 - 1 and l0 - 1 <= ln <= l1 - 1: return True
            return False
        file_ents = set()
        for (l0, l1, e, n) in ranges: file_ents |= e
        def fields_here(ln):
            """field and constructor names of the structures, classes and inductive types that the declarations
            covering line ln (all declarations of the file, for a line outside them) depend on or are"""
            cov = [n for (l0, l1, e, n) in ranges if l0 - 1 <= ln <= l1 - 1] or [n for (l0, l1, e, n) in ranges]
            out = set()
            for t in types_of(p, cov): out |= type_fields(p, t)
            return out
        only = outside[p].get(path)                    # a file read only for its lines outside declarations
        for ln, ml in enumerate(mlines):
            if not any(w in ml for w in words): continue
            if only is not None and ln not in only: continue
            if IMPORT.match(ml): continue              # module names are not renamed here
            ns, opens, sec = sc[ln]
            if sec: continue                           # section labels are not names
            head = NS.match(ml)
            ol = OPEN_LIST.match(ml)
            for m in CHAIN.finditer(ml):
                tok = m.group(0); start = m.start() + (1 if tok.startswith('@') else 0); tok = tok.lstrip('@')
                comps = split_chain(tok)
                if not any(c in words for c in comps): continue
                if MODULE.match(tok) and re.search(r'\bfrom\s+$', ml[:m.start()]): continue   # open private ... from <module>
                lead_dot = start > 0 and ml[start - 1] == '.'
                pos = start
                for i, c in enumerate(comps):
                    a = pos; pos += len(c) + 1
                    if c not in words: continue
                    written = comps[:i + 1]; why = ''
                    inside = [(e, n) for (l0, l1, e, n) in ranges if l0 - 1 <= ln <= l1 - 1]
                    cands = set()
                    for e, n in inside: cands.update(x for x in e if x.split('.')[-1] == c)
                    path_like = [x for x in sorted(all_ents) if x.split('.')[-len(written):] == written] if len(written) > 1 else []
                    field_risk = False
                    if head and head.group(1) in ('namespace', 'end'):
                        kind = head.group(1)
                        if kind == 'namespace': full = '.'.join(ns + written)
                        else:
                            arg = split_chain(head.group(2)); full = '.'.join(ns[:len(ns) - len(arg)] + written)
                        res = [full] if full in all_ents else []
                    elif OPEN_CMD.match(ml) and not (ol and a > ol.end(1)) and not lead_dot:
                        kind = 'open'                  # a namespace being opened
                        # `open A B.c`: B is looked up with A already open (Lean opens them one by one)
                        same = [t for t in re.findall(r"[^\s()\[\]]+", re.sub(r'\([^)]*\)', ' ', ml[OPEN_CMD.match(ml).end():a]))
                                if t not in ('scoped', 'hiding', 'renaming', 'private') and not t.startswith('→')]
                        tg = open_targets(written, ns, opens + same, prefixes[p])
                        news = {ren[(p, x)][0] if (p, x) in ren else x for x in tg}
                        res = tg if len(tg) == 1 else []
                        if len(tg) > 1 and any((p, x) in ren for x in tg): why = 'opens ' + ' and '.join(tg)
                        elif len(tg) > 1: res = tg[:1]          # several, none renamed: nothing changes
                    elif ol and a > ol.end(1):
                        kind = 'open list'             # open A (b c): b is A.b
                        res = resolve(split_chain(ol.group(1)) + written, sorted(all_ents), ns, opens)
                    elif cands:
                        kind = 'decl'
                        cl = sorted(cands)
                        q = [x for x in cl if x.split('.')[-len(written):] == written] if len(written) > 1 else cl
                        if q: cl = q
                        else: field_risk = True        # x.c with x a term: generalized field notation
                        if len(written) == 1 or lead_dot: field_risk = True
                        res = cl if len(cl) == 1 else resolve(written, cl, ns, opens)
                        if len(res) != 1 and len(set(ren.get((p, x), (x,))[0] for x in cl)) == 1:
                            res = cl[:1]                # every candidate gets the same new name (or none is renamed)
                        elif len(res) != 1 and field_risk and len(written) > 1 and all((p, x) in ren for x in cl) \
                                and len({ren[(p, x)][2] for x in cl}) == 1:
                            res = cl[:1]                # x.c: every candidate gets the same new word
                        if len(res) != 1: why = ' '.join(cl)
                    else:
                        kind = 'outside' if not inside else 'nodep'
                        res = resolve(written, sorted(all_ents), ns, opens) if not lead_dot else []
                        if len(res) != 1 and not path_like:
                            # x.c in a `variable` line or a binder: the one constant with this word that the
                            # file's declarations use
                            fc = sorted(x for x in file_ents if x.split('.')[-1] == c)
                            if len(fc) == 1: res = fc; kind += ' (file)'
                            field_risk = True
                        elif len(written) == 1 or lead_dot: field_risk = True
                    renamed_word = any((p, x) in ren for x in all_ents if x.split('.')[-1] == c)
                    dkey = (path, ml.strip(), tok)
                    if dkey in DECISIONS:
                        d = DECISIONS[dkey]; used_decisions.add(dkey)
                        if d == 'keep': report[('decided', 'kept')] += 1
                        else:
                            assert (p, d) in ren and d.split('.')[-1] == c, (dkey, d)
                            edits[ln].append((a, c, ren[(p, d)][2])); report[('decided', 'renamed')] += 1
                        continue
                    if len(written) == 1 and (ln, a) in assigns:
                        report[('named argument or field value', 'kept')] += 1   # never a constant
                        continue
                    if len(written) == 1 and not lead_dot and kind not in ('namespace', 'end', 'open list') and shadow(ln, c):
                        if not res or kind == 'nodep':
                            report[('local', 'kept')] += 1  # no constant with this word is used here: a local
                            continue
                        if renamed_word:
                            unresolved.append((p, path, ln + 1, tok, 'possibly local', ' | '.join(res) or '-'))
                        report[('possibly local', 'held')] += 1
                        continue
                    affected = [x for x in res if (p, x) in ren]
                    if len(written) == 1 and HEADER.match(ml[:a]) and any(res and res[0] in e for e, n in inside if n == res[0] or n.startswith(res[0] + '.')):
                        field_risk = False              # the name in a declaration's own header
                    if affected and field_risk and c in fields_here(ln):
                        unresolved.append((p, path, ln + 1, tok, 'possibly a field', ' | '.join(res)))
                        report[('possibly a field', 'held')] += 1
                        continue
                    if len(res) == 1:
                        report[(kind, 'renamed' if affected else 'kept')] += 1
                        if affected:
                            edits[ln].append((a, c, ren[(p, res[0])][2]))
                            if REVIEW and kind != 'decl': print('REVIEW', kind, p, path, ln + 1, tok, '->', res[0])
                            if kind not in ('decl', 'namespace', 'end', 'open', 'open list') and not any(
                                    x == res[0] or x.startswith(res[0] + '.') for x in file_ents):
                                unresolved.append((p, path, ln + 1, tok, kind + ': no declaration of the file uses it', res[0]))
                    else:
                        if renamed_word:
                            unresolved.append((p, path, ln + 1, tok, kind, ' | '.join(res) or why or '-'))
                        report[(kind, 'unresolved' if renamed_word else 'kept (no renamed candidate)')] += 1
        if not edits: continue
        # ---- the new text, with the layout rule of tools/final/rename.py
        shift = {}
        for pl in sorted(edits):
            line = lines[pl]; es = edits[pl]
            pi = len(line) - len(line.lstrip(' '))
            anchors = []
            for m in re.finditer(r"(?<![\w'.])(?:by|calc)\s+(?=\S)", mlines[pl]):
                y = m.end(); D = sum(len(nw) - len(old) for a_, old, nw in es if a_ < y)
                if D > 0: anchors.append((y, D))
            if not anchors: continue
            j = pl + 1; sub = None
            while j < len(lines):
                lj = lines[j]; sj = lj.lstrip(' ')
                if not sj: j += 1; continue
                c_ = len(lj) - len(sj)
                if c_ <= pi: break
                needc = 0
                for y, D in anchors:
                    if c_ >= y: needc = max(needc, D)
                    else:
                        for mm in re.finditer(r"(?:<;>|;)\s*(?=\S)", lj):
                            x = mm.end()
                            if y <= x < y + D: needc = max(needc, y + D - x)
                if sub and c_ > sub[0]: needc = max(needc, sub[1])
                elif needc: sub = (c_, needc)
                else: sub = None
                if needc: shift[j] = max(shift.get(j, 0), needc)
                j += 1
        new_lines = list(lines)
        for ln, es in edits.items():
            line = lines[ln]; res_ = []; q_ = 0
            for a, old, nw in sorted(es):
                assert line[a:a + len(old)] == old, (p, path, ln, a, old)
                res_.append(line[q_:a]); res_.append(nw); q_ = a + len(old)
            res_.append(line[q_:]); new_lines[ln] = ''.join(res_)
        for ln, sh in shift.items(): new_lines[ln] = ' ' * sh + new_lines[ln]
        new_text = '\n'.join(new_lines)
        # ---- the record: the same edits, in columns of the tree before step 4
        mod = path.replace('/', '.')
        if mod in by_final: ei = by_final[mod]
        else: entries.append([mod, mod, {}]); ei = len(entries) - 1; by_final[mod] = ei
        rec = entries[ei][2]
        old_rec = {k: list(v) for k, v in rec.items()}
        for ln in sorted(set(edits) | set(shift)):
            v = rec.get(str(ln), [0])
            _, sh, spans = unapply_line(lines[ln], v)
            spans = [list(s) for s in spans]; extra = []
            for a, old, nw in sorted(edits.get(ln, []), reverse=True):
                where = to_before(a, sh, [tuple(s) for s in spans])
                if where[0] == 'in':
                    idx, off = where[1], where[2]
                    t = spans[idx][2]; assert t[off:off + len(old)] == old
                    spans[idx][2] = t[:off] + nw + t[off + len(old):]
                else:
                    extra.append([where[1], len(old), nw])
            allsp = sorted([tuple(s) for s in spans] + [tuple(s) for s in extra])
            v2 = [sh + shift.get(ln, 0)]
            for a, n, t in allsp: v2 += [a, n, t]
            rec[str(ln)] = v2
        entries[ei][2] = dict(sorted(rec.items(), key=lambda kv: int(kv[0])))
        # ---- check: the record must turn the tree before step 4 into the old text and into the new text
        for ln in sorted(set(edits) | set(shift)):
            before, _, _ = unapply_line(lines[ln], old_rec.get(str(ln), [0]))
            k = str(ln)
            got_old = apply(before, {'0': old_rec[k]}) if k in old_rec else before
            got_new = apply(before, {'0': entries[ei][2][k]})
            if got_old != lines[ln] or got_new != new_lines[ln]:
                unresolved.append((p, path, ln + 1, '', 'record check failed', repr(got_new)))
        # a file edited after the release (edits/base/) is checked whole: its record must turn it into the new text
        bp = os.path.join(ROOT, 'edits', 'base', PMAP[p], 'src', *entries[ei][0].split('.')) + '.lean'
        if os.path.exists(bp):
            base = open(bp, encoding='utf-8', newline='').read()
            if apply(base, entries[ei][2]) != new_text: unresolved.append((p, path, 0, '', 'edited file: record check failed', bp))
            report[('edited file', 'checked whole')] += 1
        changed_files[(p, path)] = (fp, new_text, len(edits), len(shift))
        changed = True
    if changed: new_records[p] = (occ_path, entries)

print('occurrences:', dict(report))
print('files changed:', len(changed_files), 'in', len({p for p, _ in changed_files}), 'projects;',
      'lines moved right:', sum(v[3] for v in changed_files.values()))
for x in unresolved: print('UNRESOLVED', *x)
for k in DECISIONS:
    # a decision for a line that has been renamed already no longer matches; that is an error only if there is work
    if k not in used_decisions:
        print('UNUSED DECISION', *k)
        if changed_files: unresolved.append(k)
if not changed_files: print('nothing to change (already applied?)')
if unresolved: print(len(unresolved), 'unresolved'); sys.exit(1)
if WRITE:
    for (p, path), (fp, new_text, ne, ns_) in changed_files.items():
        with open(fp, 'w', encoding='utf-8', newline='') as f: f.write(new_text)
    for p, (occ_path, entries) in new_records.items():
        data = ''.join(json.dumps(e, ensure_ascii=False, separators=(',', ':')) + '\n' for e in entries).encode('utf-8')
        with open(occ_path, 'wb') as raw:
            with gzip.GzipFile(filename=os.path.basename(occ_path)[:-3], mode='wb', fileobj=raw, mtime=0) as gz: gz.write(data)
    print('written')
