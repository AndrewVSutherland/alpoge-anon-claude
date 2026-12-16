"""Occurrence-resolved renaming of the readable tree.

Every identifier occurrence that Lean resolved to a constant is listed, with its source range, in the .ilean
files of the build of the tree.  A name map says, for a qualified prefix (a declaration, a namespace, a
structure field) what its last component becomes.  For each occurrence the text at the range is aligned with
the constant's name from the right and the aligned components are replaced.

Things that mention names without leaving a reference are handled syntactically: namespace / end / open /
export commands, section labels, fields used as local names inside the structure that declares or inherits
them, and the few places where Lean records nothing (notation and macro bodies, some type ascriptions).

A new spelling can clash with another name in scope (a Mathlib lemma of the same name, say).  Where the
candidates Lean would consider change, the reference is written with more of its namespace, or a Mathlib
reference is written with `_root_.`, so that it resolves as before.
"""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool')
from common import *

POSTFIX = re.compile(r"(?<=[)\]⟩}])\.((?:[^\W\d][\w'!?]*)(?:\.[^\W\d][\w'!?]*)*)")
CASE_TAG = re.compile(r"(?:(?<![\w'.])case'?\s+|(?:^|\s)\|\s*)([^\W\d][\w'!?]*)(?=\s|$)")
OPEN_IN = re.compile(r"(?<![\w.'])open\s+((?:[^\W\d][\w.']*\s+)+?)in\b")
NAMED_ARG_BEFORE = re.compile(r"\(\s*$")
NAMED_ARG_AFTER = re.compile(r"\s*:=")
IDENT = re.compile(r"(?<![\w'.«»!?])@?(?:[^\W\d][\w'!?]*|«[^»]*»)(?:\.(?:[^\W\d][\w'!?]*|«[^»]*»))*")
PROJ_ROOT = re.compile(r'^(P|Q|R|Statements)(\.|$)')
NAME = r"[^\W\d][\w'!?]*"


class Namer:
    """pre: current qualified prefix -> new last word;  word: current word -> new word (any position)."""
    def __init__(self, pre, word, struct_last=None, toparent=None):
        self.pre, self.word = pre, word
        self.struct_last = struct_last or {}      # last word -> [qualified structure names]
        self.toparent = toparent or {}            # (child qualified, 'toX') -> parent qualified
        self.cache = {}
        self._labels = None
        self.explicit = frozenset()

    def label(self, w):
        """new spelling of a bare label (a section name): only when every renamed thing called w gets one new word"""
        if self._labels is None:
            d = collections.defaultdict(set)
            for k, v in self.pre.items(): d[k.rpartition('.')[2]].add(v)
            self._labels = {k: next(iter(v)) for k, v in d.items() if len(v) == 1}
        return self.word.get(w, self._labels.get(w, w))

    def parent(self, name):
        """the structure that the parent projection `name` (= child.toX) projects to, if determined"""
        child, _, w = name.rpartition('.')
        if not (len(w) > 2 and w.startswith('to') and w[2:] in self.struct_last): return None
        if name in self.explicit: return None          # a declaration somebody wrote, not a projection Lean generated
        par = self.toparent.get((child, w))
        if par is not None: return par
        cands = self.struct_last[w[2:]]
        return cands[0] if len({self.last(c) for c in cands}) == 1 else None

    def last(self, name):
        """new last component of the constant or namespace `name` (current qualified)"""
        if name in self.pre: return self.pre[name]
        w = name.rpartition('.')[2]
        if w in self.word: return self.word[w]
        par = self.parent(name)
        if par is not None: return 'to' + self.last(par)
        return w

    def parts(self, name):
        r = self.cache.get(name)
        if r is None:
            ps = name.split('.')
            r = self.cache[name] = [self.last('.'.join(ps[:i + 1])) for i in range(len(ps))]
        return r

    def rename(self, name):
        return '.'.join(self.parts(name))


def split_ident(t):
    """components of a dotted identifier text (no @, no leading dot)"""
    out, cur, q = [], '', False
    for ch in t:
        if ch == '«': q = True; cur += ch
        elif ch == '»': q = False; cur += ch
        elif ch == '.' and not q: out.append(cur); cur = ''
        else: cur += ch
    out.append(cur)
    return out


WORDS = re.compile(NAME)
NAME_AT = re.compile(NAME)
OPENB = {'(': ')', '{': '}', '[': ']', '⦃': '⦄', '⟨': '⟩'}
CLOSEB = set(OPENB.values())
NOTNAME = {'by', 'fun', 'show', 'from', 'this', 'in', 'at', 'with', 'using', 'then', 'else', 'if', 'do', 'have', 'let', 'match'}

def binder_list(s, i):
    """names bound by a binder list starting at s[i:] (plain names and bracket groups, as after `fun`, `∀`, or the
    name of a declaration); stops at the first thing that is neither"""
    out = set(); n = len(s)
    while i < n:
        while i < n and s[i] in ' \t\n': i += 1
        if i >= n: break
        ch = s[i]
        if ch in OPENB:
            stack = [OPENB[ch]]; j = i + 1; colon = -1
            while j < n and stack:
                c = s[j]
                if c in OPENB: stack.append(OPENB[c])
                elif c in CLOSEB:
                    if c == stack[-1]: stack.pop()
                elif c == ':' and len(stack) == 1 and colon < 0 and s[j + 1:j + 2] != '=': colon = j
                j += 1
            inner = s[i + 1:(colon if colon >= 0 else j - 1)]
            if colon >= 0 or ch in '{⦃⟨' or ',' in inner: out.update(w for w in WORDS.findall(inner) if w not in NOTNAME)
            i = j; continue
        m = NAME_AT.match(s, i)
        if m and m.group(0) not in NOTNAME: out.add(m.group(0)); i = m.end(); continue
        break
    return out, i

BINDKW = re.compile(r"(?<![\w'.])(?:fun|λ|∀|∃!?|∑|∏|⨆|⨅|⋃|⋂|∫|Σ)(?![\w'])|[∀∃λ∑∏⨆⨅⋃⋂∫]")
TACKW = re.compile(r"\b(intro|rintro|intros|ext|funext|rename_i|next|choose|by_contra!?|contrapose!?|include|omit|case)\b([^\n;]*)")
HEADKW = re.compile(r"\b(have|let|set|obtain|suffices|replace|wlog|by_cases|generalize)\b\s*(⟨[^\n]*?⟩|" + NAME + r")?")
WITH = re.compile(r"\b(?:rcases|obtain|cases'?|induction'?|rintro|set|simp_all|simp)\b[^\n]*?\bwith\b([^\n]*)")
ARM = re.compile(r"(?:^|\s)\|([^|=\n]{0,200})=>")
SETB = re.compile(r"\{\s*(" + NAME + r")\s*(?::|∈|\|)")
DECL_LINE = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|public|nonrec|partial|unsafe|scoped|local)\s+)*(theorem|lemma|def|abbrev|instance|structure|class|inductive|example|macro|notation|syntax|elab|infixl|infixr|infix|prefix|postfix|variable|namespace|section|end|open|export|universe|set_option|attribute|mutual|deriving)\b")

def chunk_binders(text, kw):
    out = set()
    if kw in ('theorem', 'lemma', 'def', 'abbrev', 'instance', 'structure', 'class', 'inductive', 'example', 'variable'):
        m = DECL_LINE.match(text); i = m.end()
        if kw not in ('example', 'variable'):
            mm = re.compile(r"\s*(?!:)[^\s\(\{\[⦃:]+").match(text, i)        # the declaration's name, if any
            if mm and not (kw == 'instance' and mm.group(0).strip().startswith(('[', '('))): i = mm.end()
        out |= binder_list(text, i)[0]
    for m in BINDKW.finditer(text): out |= binder_list(text, m.end())[0]
    for m in TACKW.finditer(text): out.update(w for w in WORDS.findall(re.split(r":=|=>|\bat\b|\bwith\b", m.group(2), maxsplit=1)[0]) if w not in NOTNAME)
    for m in HEADKW.finditer(text):
        if m.group(2): out.update(WORDS.findall(m.group(2)))
    for m in WITH.finditer(text): out.update(w for w in WORDS.findall(re.split(r":=|=>|;|\bat\b", m.group(1), maxsplit=1)[0]) if w not in NOTNAME)
    for m in ARM.finditer(text): out.update(WORDS.findall(m.group(1)))
    for m in SETB.finditer(text): out.add(m.group(1))
    return out

def binder_names(text):
    """for every line, the names bound as locals in the declaration it belongs to (binders, patterns, introduced
    hypotheses), and the file's `variable`s: a heuristic used only where Lean recorded no reference"""
    lines = text.split('\n'); starts = [i for i, line in enumerate(lines) if DECL_LINE.match(line)]
    if not starts or starts[0] != 0: starts = [0] + starts
    res = [frozenset()] * len(lines); variables = set()
    for a, b in zip(starts, starts[1:] + [len(lines)]):
        m = DECL_LINE.match(lines[a]); kw = m.group(1) if m else ''
        names = frozenset(chunk_binders('\n'.join(lines[a:b]), kw))
        if kw == 'variable': variables |= names
        for i in range(a, b): res[i] = names
    return res, variables


class FileRenamer:
    def __init__(self, namer, nsall, consts, modmap=None, structs=None, affected=(), ext=frozenset(),
                 extns=frozenset(), projnew=frozenset(), nsnew=frozenset(), danger=frozenset()):
        self.N, self.nsall, self.consts, self.modmap = namer, nsall, consts, modmap or {}
        self.structs = structs or {}              # module -> [(struct, l0, l1, {local name: qualified field})]
        self.affected = set(affected)
        self.kept_last = None          # last words of constants that keep their name (set lazily)
        self.gfield = None             # project-wide: field word -> {constant: number of recorded accesses x.f}
        self.out_field = None          # this file's recorded accesses, for collecting gfield
        self.ext, self.extns, self.projnew, self.nsnew, self.danger = ext, extns, projnew, nsnew, danger
        self.cid, self.nid, self.cmask, self.nmask, self.privdefs = {}, {}, None, None, {}
        self.relayout = frozenset()

    def kept(self):
        if self.kept_last is None:
            N = self.N
            self.kept_last = {c.rpartition('.')[2] for c in self.consts if c.rpartition('.')[2] in self.affected and N.last(c) == c.rpartition('.')[2]}
        return self.kept_last

    def c_vis(self, n):
        """is the project constant visible from the file (defined in it or in a module it imports)?"""
        if self.cmask is None: return True
        i = self.cid.get(n)
        return i is None or (self.cmask >> i) & 1 == 1

    def ns_vis(self, n):
        if self.nmask is None: return True
        i = self.nid.get(n)
        return i is None or (self.nmask >> i) & 1 == 1

    def ns_new(self, text_comps, abs_ns):
        return self.N.parts(abs_ns)[-len(text_comps):]

    def resolve_ns(self, comps, cur, opens):
        """the project namespaces `open comps` opens: the innermost one found through the current namespace,
        then every one found through a namespace already open (Lean's resolveNamespace)"""
        if comps and comps[0] == '_root_':
            a = '.'.join(comps[1:]); return [a] if a in self.nsall and self.ns_vis(a) else []
        out = []
        for i in range(len(cur), -1, -1):
            a = '.'.join(cur[:i] + comps)
            if a in self.nsall and self.ns_vis(a): out.append(a); break
        t = '.'.join(comps)
        for o in opens:
            if '\x00' in o:
                o, nm = o.split('\x00')
                if comps[0] != nm: continue
            a = o + '.' + t
            if a in self.nsall and self.ns_vis(a) and a not in out: out.append(a)
        return out

    def resolve_ns_new(self, comps, curN, opens_old):
        """resolve_ns in the renamed world: which project namespaces (given by their current names) `open comps`
        would open when written in the new names, inside the new namespace curN, with opens_old already open"""
        m = self.nsnew_old; out = []
        for i in range(len(curN), -1, -1):
            o = m.get('.'.join(curN[:i] + comps))
            if o is not None and self.ns_vis(o): out.append(o); break
        t = '.'.join(comps)
        for oo in opens_old:
            if '\x00' in oo:
                oo, nm = oo.split('\x00')
                if comps[0] != self.N.parts(oo + '.' + nm)[-1]: continue
            o = m.get('.'.join(self.N.parts(oo)) + '.' + t)
            if o is not None and self.ns_vis(o) and o not in out: out.append(o)
        return out

    def resolve_const(self, comps, cur, opens):
        """(project constants, number of text components taken) for a dotted name Lean left no reference for"""
        root = comps[0] == '_root_'
        body = comps[1:] if root else comps
        for k in range(len(body), 0, -1):
            head = body[:k]; hits = []
            if root:
                if '.'.join(head) in self.consts and self.c_vis('.'.join(head)): hits = ['.'.join(head)]
            else:
                for i in range(len(cur), -1, -1):
                    a = '.'.join(cur[:i] + head)
                    if a in self.consts and self.c_vis(a): hits.append(a); break
                for o in opens:
                    if '\x00' in o:
                        o, nm = o.split('\x00')
                        if head[0] != nm: continue
                    a = o + '.' + '.'.join(head)
                    if a in self.consts and self.c_vis(a) and a not in hits: hits.append(a)
            if hits: return hits, k
        return [], 0

    @staticmethod
    def cands(t, cur, opens, has):
        """the constants Lean considers for the name t (resolveGlobalName, without aliases)"""
        out = []
        for i in range(len(cur), 0, -1):
            a = '.'.join(cur[:i]) + '.' + t
            if has(a): out.append(a)
        if out: return out
        if has(t): out.append(t)
        t0 = t.split('.', 1)[0]
        for o in opens:
            if '\x00' in o:
                o, nm = o.split('\x00')
                if t0 != nm: continue
            a = o + '.' + t
            if has(a) and a not in out: out.append(a)
        return out

    def run(self, text, ilean, mod):
        N = self.N
        lines = text.split('\n')
        edits = collections.defaultdict(dict)     # line -> {(c0,c1): new text}
        covered = collections.defaultdict(list)   # line -> [(c0,c1)]
        log = []
        u16 = {}
        has_old = lambda n: n in self.ext or (n in self.consts and self.c_vis(n))
        has_new = lambda n: n in self.ext or (n in self.projnew and self.c_vis(self.projnew[n]))
        def cols(ln, c0, c1):
            m = u16.get(ln)
            if m is None: m = u16[ln] = u16map(lines[ln])
            L = len(m) - 1
            return m[min(c0, L)], m[min(c1, L)]
        def put(ln, a, b, new, why):
            old = lines[ln][a:b]
            if new == old: return
            prev = edits[ln].get((a, b))
            if prev is not None and prev != new: log.append(('conflict', ln + 1, old, prev + ' / ' + new)); return
            edits[ln][(a, b)] = new
        def is_cov(ln, a, b):
            return any(x <= a and b <= y for x, y in covered.get(ln, ()))
        # ---- 1. namespace commands, imports; the namespaces in force on every line
        stack = []          # ('ns', namespace before, word, new word) per component | ('sec', name, new) | ('mutual',)
        cur = []; opens = [[]]; eopens = [[]]; ctx_of = {}
        def all_opens(): return [o for fr in opens for o in fr]
        def all_eopens(): return [o for fr in eopens for o in fr]
        def open_tokens(ln, base, text_, kw, state):
            for mm in re.finditer(r"\(|\)|→|,|[^\s(),→]+", text_):
                tk = mm.group(0); a = base + mm.start(); b = a + len(tk)
                if tk == 'scoped': state['scoped'] = True; continue
                if tk == 'hiding': state['mode'] = 'names'; continue
                if tk == 'renaming': state['mode'] = 'ren'; state['arrow'] = False; continue
                if tk == '(':
                    state['mode'] = 'names'; state['partial'] = True
                    la = state.pop('last_added', None)          # the namespace itself is not opened, only the names listed
                    if la:
                        for x in la[1]:
                            if x in la[0]: la[0].remove(x)
                    continue
                if tk == ')': state['mode'] = 'ns'; continue
                if tk == ',': state['arrow'] = False; continue
                if tk == '→': state['arrow'] = True; continue
                if state['mode'] == 'ns':
                    tc = split_ident(tk); root = tc[0] == '_root_'
                    body = tc[1:] if root else tc
                    res = self.resolve_ns(tc, cur, all_opens() + state.setdefault('local', []))
                    state['ns'] = res
                    keep = kw == 'open' and not state['in'] and not state['scoped']
                    if res:
                        news = []
                        curN = N.parts('.'.join(cur)) if cur else []
                        for r in res:
                            full = N.parts(r); nw = None
                            if root: nw = '.'.join(['_root_'] + self.ns_new(body, r))
                            elif not getattr(self, 'nsnew_old', None): nw = '.'.join(self.ns_new(body, r))
                            else:
                                # as written, but longer if in the new names the short form would open another namespace
                                for k in range(len(body), len(full) + 1):
                                    got = self.resolve_ns_new(full[-k:], curN, all_opens() + state.get('local', []))
                                    if r in got and set(got) <= set(res): nw = '.'.join(full[-k:]); break
                                if nw is None: nw = '_root_.' + '.'.join(full)
                                if nw != '.'.join(self.ns_new(body, r)): log.append(('open-qualified', ln + 1, tk, nw))
                            if nw not in news: news.append(nw)
                        if len(news) > 1: log.append(('open-split', ln + 1, tk, ' '.join(news)))
                        put(ln, a, b, ' '.join(news), 'open')
                        if keep: opens[-1].extend(res); state['last_added'] = (opens[-1], list(res))
                        else: state['local'].extend(res); state['last_added'] = (state['local'], list(res))
                    if not root:
                        # a Mathlib namespace: is it open here as well, and would a renamed namespace now capture it?
                        t = '.'.join(body); ext = [x for x in [t] + [o + '.' + t for o in all_eopens()] if x in self.extns]
                        if ext:
                            if keep: eopens[-1].extend(ext)
                            curN = N.parts('.'.join(cur)) if cur else []
                            cap = any('.'.join(curN[:i]) + '.' + t in self.nsnew for i in range(len(curN), 0, -1))
                            was = any('.'.join(cur[:i]) + '.' + t in self.nsall for i in range(len(cur), 0, -1))
                            if cap and not was and not res:
                                put(ln, a, b, '_root_.' + t, 'open-root'); log.append(('open-root', ln + 1, tk, ''))
                    covered[ln].append((a, b))
                else:
                    if state['mode'] == 'ren' and state.get('arrow'): covered[ln].append((a, b)); continue
                    for r in (state.get('ns') or []):
                        full = r + '.' + tk
                        if full in self.consts or full in self.nsall:
                            put(ln, a, b, '.'.join(N.parts(full)[-len(split_ident(tk)):]), 'open-name')
                            if state.get('partial') and state['mode'] == 'names':
                                tgt = opens[-1] if (kw == 'open' and not state['in'] and not state['scoped']) else state.setdefault('local', [])
                                tgt.append(r + '\x00' + tk.split('.')[0])
                            break
                    covered[ln].append((a, b))
        ln = 0
        while ln < len(lines):
            line = lines[ln]; st = line.strip()
            ctx_of[ln] = (tuple(cur), tuple(all_opens()), tuple(all_eopens()))
            m = re.match(r'^(\s*)namespace\s+(\S+)\s*$', line)
            if m:
                tc = split_ident(m.group(2)); root = tc[0] == '_root_'
                body = tc[1:] if root else tc
                base_ns = [] if root else list(cur)
                absn = base_ns + body
                newp = N.parts('.'.join(absn))[-len(body):]
                a = line.index(m.group(2), len(m.group(1)) + 9); b = a + len(m.group(2))
                put(ln, a, b, '.'.join((['_root_'] if root else []) + newp), 'namespace'); covered[ln].append((a, b))
                for i, w in enumerate(body):
                    stack.append(('ns', list(cur) if i == 0 else base_ns + body[:i], w, newp[i])); opens.append([]); eopens.append([])
                cur = absn; ln += 1; continue
            m = re.match(r'^(\s*)(?:public\s+|private\s+|noncomputable\s+|@\[[^\]]*\]\s+)*section(?:\s+(\S+))?\s*$', line)
            if m:
                nl = None
                if m.group(2):
                    nl = N.label(m.group(2)); a = line.rindex(m.group(2)); covered[ln].append((a, a + len(m.group(2))))
                    put(ln, a, a + len(m.group(2)), nl, 'section')
                stack.append(('sec', m.group(2), nl)); opens.append([]); eopens.append([]); ln += 1; continue
            if re.match(r'^\s*mutual\s*$', line): stack.append(('mutual',)); ln += 1; continue
            m = re.match(r'^(\s*)end(?:\s+(\S+))?\s*$', line)
            if m:
                if not stack: log.append(('end-without-open', ln + 1, st, '')); ln += 1; continue
                if stack[-1][0] == 'mutual': stack.pop(); ln += 1; continue
                tc = split_ident(m.group(2)) if m.group(2) else [None]
                newt = []; bad = False
                for w in reversed(tc):
                    if not stack: bad = True; break
                    fr = stack.pop()
                    if len(opens) > 1: opens.pop(); eopens.pop()
                    if fr[0] == 'ns':
                        cur = fr[1]
                        if w is not None and w != fr[2]: bad = True
                        newt.append(fr[3])
                    else:
                        if w is not None and fr[1] is not None and w != fr[1]: bad = True
                        newt.append(fr[2] if (len(fr) > 2 and fr[2]) else w)
                if bad: log.append(('end-mismatch', ln + 1, st, ''))
                elif m.group(2):
                    a = line.index(m.group(2), len(m.group(1)) + 3); b = a + len(m.group(2))
                    put(ln, a, b, '.'.join(reversed(newt)), 'end'); covered[ln].append((a, b))
                ln += 1; continue
            m = re.match(r'^(\s*)(open|export)\b(.*)$', line)
            if m and re.match(r'^\s*open\s+private\b', line):
                j = ln; frm = None
                while j < len(lines) and j < ln + 8:
                    frm = re.search(r'\bfrom\s+(\S+)', lines[j]) or re.search(r'\bfrom()\s*$', lines[j])
                    if frm or re.search(r'\bin\s*$', lines[j]): break
                    j += 1
                # every module named after `from` (there can be several, and the list can run on to the next lines)
                frmods = []
                if frm:
                    q = j; seg = lines[j][frm.start(1):]; base = frm.start(1)
                    while True:
                        toks = [(q, base + t.start(), t.group(0)) for t in re.finditer(r'\S+', seg) if t.group(0) != 'in']
                        if q > j and not (toks and all(t[2] in self.modmap or t[2] in self.privdefs for t in toks)): break
                        frmods += toks
                        if re.search(r'\bin\s*$', seg) or q + 1 >= len(lines) or lines[q + 1][:1] not in (' ', '\t'): break
                        q += 1; seg = lines[q]; base = 0
                cands = [c for t in frmods for c in self.privdefs.get(t[2], ())]
                for q in range(ln, min(j, len(lines) - 1) + 1):
                    lo = lines[q].index('private') + 7 if q == ln else 0
                    hi = frm.start() if (frm and q == j) else len(lines[q])
                    for tm in re.finditer(r'\S+', lines[q][lo:hi]):
                        tk = tm.group(0); a = lo + tm.start()
                        if tk in ('in', 'from'): continue
                        hit = [c for c in cands if c == tk or c.endswith('.' + tk)]
                        covered[q].append((a, a + len(tk)))
                        if hit:
                            nw = '.'.join(N.parts(hit[0])[-len(split_ident(tk)):])
                            if nw != tk: put(q, a, a + len(tk), nw, 'open-private'); log.append(('open-private', q + 1, tk, hit[0]))
                    ctx_of[q] = (tuple(cur), tuple(all_opens()), tuple(all_eopens()))
                for q, a, tk in frmods:
                    covered[q].append((a, a + len(tk)))
                    if tk in self.modmap: put(q, a, a + len(tk), self.modmap[tk], 'import')
                    if q > j: ctx_of[q] = (tuple(cur), tuple(all_opens()), tuple(all_eopens()))
                ln = max([j] + [t[0] for t in frmods]) + 1; continue
            if m:
                rest = m.group(3); base = len(m.group(1)) + len(m.group(2))
                mi = re.search(r'\s+in\b', rest)
                state = dict(mode='ns', ns=None, arrow=False, scoped=False, partial=False, **{'in': bool(mi)})
                open_tokens(ln, base, rest[:mi.start()] if mi else rest, m.group(2), state)
                if not mi and m.group(1) == '':     # continuation lines of a command-level open
                    while ln + 1 < len(lines) and lines[ln + 1][:1] in (' ', '\t') and lines[ln + 1].strip():
                        ln += 1
                        ctx_of[ln] = (tuple(cur), tuple(all_opens()), tuple(all_eopens()))
                        open_tokens(ln, 0, lines[ln], m.group(2), state)
                ln += 1; continue
            m = re.match(r'^(\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?)(\S+)\s*$', line)
            if m:
                a = len(m.group(1)); covered[ln].append((a, a + len(m.group(2))))
                if m.group(2) in self.modmap: put(ln, a, a + len(m.group(2)), self.modmap[m.group(2)], 'import')
            # `open A B in <term or tactic>` written inside a line
            for mo in OPEN_IN.finditer(line):
                if mo.start() == len(line) - len(line.lstrip()): continue        # a command, handled above
                state = dict(mode='ns', ns=None, arrow=False, scoped=False, partial=False, **{'in': True})
                open_tokens(ln, mo.start(1), mo.group(1), 'open', state); log.append(('open-in-term', ln + 1, mo.group(0)[:60], ''))
            ln += 1
        newctx = {}
        def ctx_new(c):
            r = newctx.get(c)
            if r is None:
                cur_, pop, eop = c
                r = newctx[c] = (N.parts('.'.join(cur_)) if cur_ else [], [(N.rename(o) if '\x00' not in o else N.rename(o.split('\x00')[0]) + '\x00' + N.parts(o.replace('\x00', '.'))[-1]) for o in pop] + list(eop))
            return r
        # ---- 2. occurrences recorded by Lean
        seen_text = collections.defaultdict(collections.Counter)   # how the file's resolved references spell each constant
        seen_field = collections.defaultdict(collections.Counter)  # ... and which constant each resolved field access .f is
        for key, v in ilean['references'].items():
            kk = json.loads(key)
            if 'c' not in kk: continue
            project = bool(PROJ_ROOT.match(kk['c'].get('m', '')))
            raw = kk['c']['n']; name = strip_private(raw); private = raw != name
            comps = name.split('.')
            newc = N.parts(name) if project else comps
            defn = v.get('definition')
            rngs = ([defn] if defn else []) + v['usages']
            for ri, r in enumerate(rngs):
                if r[0] != r[2]: continue
                ln = r[0]; a, b = cols(ln, r[1], r[3]); t = lines[ln][a:b]
                covered[ln].append((a, b))
                isdef = defn is not None and ri == 0
                off = 0
                if t.startswith('@'): off = 1
                dot = t[off:].startswith('.')
                if dot: off += 1
                tc = split_ident(t[off:])
                root = bool(tc) and tc[0] == '_root_'
                body = tc[1:] if root else tc
                if not body or not all(body): continue
                s = 0
                while s < len(body) and s < len(comps) and body[-1 - s] == comps[-1 - s]: s += 1
                if s == 0: continue                       # the text does not spell the name (keyword, numeral, notation)
                field_access = a > 0 and lines[ln][a - 1] == '.'      # x.f : resolved through the type of x, not by name
                if project and s == len(body) and not isdef:
                    (seen_field if field_access and len(body) == 1 else seen_text)['.'.join(body)][name] += 1
                newbody = list(body)
                if project:
                    newbody[len(body) - s:] = newc[len(comps) - s:]
                    if s < len(body):                     # an alias (export): the written prefix is some other namespace
                        pc = body[:len(body) - s]; c0 = ctx_of.get(ln)
                        res = self.resolve_ns(pc, list(c0[0]), list(c0[1])) if c0 else []
                        if not res and '.'.join(pc) in self.nsall: res = ['.'.join(pc)]
                        if res: newbody[:len(pc)] = self.ns_new(pc, res[0])
                        else: log.append(('alias-prefix', ln + 1, t, name))
                # would the reference still resolve to the same constant?
                if not (root or dot or isdef or private or field_access) and s == len(body) and self.danger and any(w in self.danger for w in newbody):
                    c = ctx_of.get(ln)
                    if c is not None:
                        cur_, pop, eop = c
                        old = self.cands('.'.join(body), list(cur_), list(pop) + list(eop), has_old)
                        if name in old:
                            curN, opN = ctx_new(c)
                            target = '.'.join(newc)
                            want = {(N.rename(x) if x in self.consts else x) for x in old}
                            got = set(self.cands('.'.join(newbody), curN, opN, has_new))
                            if not (target in got and got <= want):
                                fixed = None
                                if project:
                                    for k in range(len(newbody) + 1, len(newc) + 1):
                                        if set(self.cands('.'.join(newc[-k:]), curN, opN, has_new)) == {target}: fixed = newc[-k:]; break
                                if fixed is None: fixed = ['_root_'] + newc
                                log.append(('qualified' if project else 'qualified-mathlib', ln + 1, '.'.join(newbody), '.'.join(fixed)))
                                newbody = fixed
                new = t[:off] + '.'.join((['_root_'] if root else []) + newbody)
                if new != t: put(ln, a, b, new, 'ref')
        # ---- 3. fields used as local names inside the structure that declares or inherits them
        for sname, l0, l1, local in self.structs.get(mod, ()):
            for ln in range(l0 - 1, min(l1, len(lines))):
                line = lines[ln]
                for mm in IDENT.finditer(line):
                    tk = mm.group(0)
                    if tk.startswith('@'): continue
                    first = tk.split('.', 1)[0]
                    q = local.get(first)
                    if q is None: continue
                    a = mm.start(); b = a + len(first)
                    if is_cov(ln, a, b): continue
                    covered[ln].append((a, b))
                    nw = N.last(q)
                    if nw != first: put(ln, a, b, nw, 'field-local')
        # ---- 4a. case tags (`case w =>`, `| w =>` after cases/induction/match): the tag is the last word of a
        #          constructor or of a structure field, and Lean records no reference for it
        for ln, line in enumerate(lines):
            for mm in CASE_TAG.finditer(line):
                w = mm.group(1); a, b = mm.start(1), mm.end(1)
                nl = getattr(self, 'tags', {}).get(w)
                if nl is None or nl == w or is_cov(ln, a, b): continue
                covered[ln].append((a, b))
                put(ln, a, b, nl, 'case-tag'); log.append(('case-tag', ln + 1, w, nl))
        self.out_field = {w: dict(c) for w, c in seen_field.items()}
        def field_new(w, where):
            """new spelling of a field access .w that Lean left no reference for: as this file's recorded accesses of
            .w resolve; else as the project's do; else the one new word every renamed .w gets, if nothing called w is kept"""
            ev_ = seen_field.get(w)
            if ev_: return N.last(ev_.most_common(1)[0][0])
            g = self.gfield.get(w) if self.gfield else None
            if g:
                news = collections.Counter()
                for c_, n_ in g.items(): news[N.last(c_)] += n_
                nw, n = news.most_common(1)[0]
                if n < sum(news.values()): log.append(('field-by-majority', where, w, f'{nw} {n}/{sum(news.values())}'))
                return nw
            if w in self.kept():
                if N.label(w) != w: log.append(('field-kept-ambiguous', where, w, ''))
                return w
            return N.label(w)
        # ---- 4. names Lean left no reference for (notation and macro bodies, a few elaborators): resolve them
        #         the way Lean resolves a global name, from the namespaces in force on that line; a field access
        #         x.f there is renamed the way the file's recorded accesses of .f resolve
        bound = None
        for ln, line in enumerate(lines):
            c = ctx_of.get(ln)
            cns, cop = (list(c[0]), list(c[1])) if c else ([], [])
            for mm in IDENT.finditer(line):
                tk = mm.group(0); off = 1 if tk.startswith('@') else 0
                a0 = mm.start() + off; tc = split_ident(tk[off:])
                if not any(w in self.affected for w in tc): continue
                if len(tc) == 1 and NAMED_ARG_BEFORE.search(line[:mm.start()]) and NAMED_ARG_AFTER.match(line[mm.end():]):
                    # `f (x := v)`: x is the name of a binder in f's signature, and binder names are never renamed
                    covered[ln].append((a0, a0 + len(tk) - off)); log.append(('named-arg-kept', ln + 1, tk, '')); continue
                pos = a0; spans = []
                for w in tc: spans.append((pos, pos + len(w))); pos += len(w) + 1
                if any(is_cov(ln, x, y) for x, y in spans): continue        # partly resolved: a local with fields
                root = tc[0] == '_root_'
                body = tc[1:] if root else tc
                hits, k = self.resolve_const(tc, cns, cop)
                same = seen_text.get('.'.join(body))
                if same and len(hits) != 1:            # spelled like references Lean did resolve in this file: follow them
                    hits, k = [same.most_common(1)[0][0]], len(body)
                if hits and k == 1 and not root:
                    if bound is None: bound = binder_names(text)
                    if tc[0] in bound[0][ln] or tc[0] in bound[1]: hits, k = [], 0     # a local name that happens to coincide
                newb = list(body); kind = None
                if hits:
                    newb[:k] = N.parts(hits[0])[-k:]; kind = 'fallback'
                    if len({tuple(N.parts(h)[-k:]) for h in hits}) > 1: log.append(('fallback-ambiguous', ln + 1, tk, ' | '.join(hits)))
                elif len(body) >= 2:
                    for k in range(len(body), 1, -1):
                        res = self.resolve_ns((['_root_'] if root else []) + body[:k], cns, cop)
                        if res: newb[:k] = self.ns_new(body[:k], res[0]); kind = 'fallback-ns'; break
                    else: k = 1
                else: k = 1
                for j in range(max(k, 1), len(body)):                        # field accesses after the resolved head
                    w = body[j]
                    if w not in self.affected: continue
                    nl = field_new(w, ln + 1)
                    if nl != w: newb[j] = nl; kind = kind or 'fallback-field'
                covered[ln].append((a0, a0 + len(tk) - off))
                if newb != body:
                    put(ln, a0, a0 + len(tk) - off, '.'.join((['_root_'] if root else []) + newb), kind)
                    log.append(((kind or 'fallback') + ('-single' if len(body) == 1 else ''), ln + 1, tk, hits[0] if hits else '.'.join(newb)))
        # ---- 4b. a field access written after a closing bracket, `(E.z 3).f`, in such a region: renamed the way the
        #          file's recorded accesses of .f resolve, or by the one new word that every renamed .f gets
        for ln, line in enumerate(lines):
            for mm in POSTFIX.finditer(line):
                pos = mm.start(1)
                for w in mm.group(1).split('.'):
                    a, b = pos, pos + len(w); pos = b + 1
                    if w not in self.affected or is_cov(ln, a, b): continue
                    nl = field_new(w, ln + 1)
                    covered[ln].append((a, b))
                    if nl != w: put(ln, a, b, nl, 'fallback-field'); log.append(('fallback-postfix', ln + 1, w, nl))
                    else: log.append(('postfix-unresolved', ln + 1, w, ''))
        # ---- layout: a tactic block that starts on a line after a name that got longer starts further right, and
        #      Lean requires what continues the block on later lines (a tactic aligned under it, or one after `;`)
        #      to be at least as far right; such lines are moved right with it. Nothing else is re-indented.
        shift = {}
        for pl in sorted(edits):
            line = lines[pl]; es = sorted(edits[pl].items())
            pi = len(line) - len(line.lstrip(' '))
            anchors = []
            for m in re.finditer(r"(?<![\w'.])(?:by|calc)\s+(?=\S)", line):
                y = m.end(); D = sum(len(new_) - (b_ - a_) for (a_, b_), new_ in es if a_ < y)
                if D > 0: anchors.append((y, D))
            if not anchors: continue
            j = pl + 1; sub = None            # sub: (indent, shift) of a shifted line whose own continuation follows
            while j < len(lines):
                lj = lines[j]; sj = lj.lstrip(' ')
                if not sj: j += 1; continue
                c = len(lj) - len(sj)
                if c <= pi: break
                need = 0
                for y, D in anchors:
                    if c >= y: need = max(need, D)
                    else:
                        for mm in re.finditer(r"(?:<;>|;)\s*(?=\S)", lj):
                            x = mm.end()
                            if y <= x < y + D: need = max(need, y + D - x)
                if sub and c > sub[0]: need = max(need, sub[1])
                elif need: sub = (c, need)
                else: sub = None
                if need: shift[j] = max(shift.get(j, 0), need)
                j += 1
        if shift: log.append(('reindent', len(shift), '', ''))
        # ---- apply (and keep a record of exactly what was replaced: self.out_edits)
        out = []; rec = {}
        for ln, line in enumerate(lines):
            es = edits.get(ln)
            if not es:
                sh = shift.get(ln, 0)
                if sh: rec[ln] = [sh]
                out.append(' ' * sh + line if sh > 0 else line[-sh:] if sh < 0 else line); continue
            items = sorted(es.items(), key=lambda x: (x[0][0], -x[0][1])); res = []; p = 0; done = [shift.get(ln, 0)]
            for (a, b), new in items:
                if a < p:
                    if b <= p: continue                    # nested in the previous edit (e.g. `@X` and `X`)
                    log.append(('overlap', ln + 1, line[a:b], new)); continue
                if a > 0 and line[a - 1] == '∂' and new[:1] in ('R', 'L') and line[a:a + 1] not in ('R', 'L'):
                    new = ' ' + new; log.append(('space-after-partial', ln + 1, line[a:b], new))
                if new != line[a:b]: done += [a, b - a, new]
                res.append(line[p:a]); res.append(new); p = b
            if len(done) > 1 or done[0]: rec[ln] = done
            res.append(line[p:]); nl = ''.join(res); sh = shift.get(ln, 0)
            out.append(' ' * sh + nl if sh > 0 else nl[-sh:] if sh < 0 else nl)
        self.out_edits = rec
        return '\n'.join(out), covered, log


def audit(text, covered, affected):
    """identifier tokens with an affected word that no recorded range or handled command covers"""
    res = []
    for ln, line in enumerate(text.split('\n')):
        cov = covered.get(ln, [])
        for m in IDENT.finditer(line):
            tk = m.group(0).lstrip('@')
            comps = split_ident(tk)
            if not any(c in affected for c in comps): continue
            pos = m.start() + (1 if m.group(0).startswith('@') else 0); un = []
            for c in comps:
                ca, cb = pos, pos + len(c); pos = cb + 1
                if c in affected and not any(x <= ca and cb <= y for x, y in cov): un.append(c)
            if un: res.append((ln + 1, tk, tuple(un), line.strip()[:160]))
    return res
