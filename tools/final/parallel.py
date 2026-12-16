"""Declarations that carry the same release code as a named declaration AND say the same thing get the same new word.
"Say the same thing" is decided on resolved references, not on text: the statement (for definitions the whole
declaration, for theorems up to the proof), with every reference to a project constant replaced by the signature of
that constant, computed the same way to a fixed depth; references to Mathlib stay as written.  So
`theorem t : P` in two namespaces matches only if the two propositions P unfold alike.
find(pre, M) -> ([(unnamed current name, named current name, word)], conflicts)"""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool')
from common import *
import hashlib, re
DEPTH = 6
BINDER = re.compile(r"[({\[⦃][^(){}\[\]⦃⦄]*[)}\]⦄]")
PROJ = re.compile(r'^(P|Q|R|Statements)(\.|$)')
_lines = {}; _refs = {}; _sig = {}
def flines(pr, path):
    k = (pr, path)
    if k not in _lines: _lines[k] = open(src_path(pr, path), encoding='utf-8').read().split('\n')
    return _lines[k]
def frefs(pr, path):
    """line -> [(py col start, py col end, constant)] for references to project constants recorded by Lean"""
    k = (pr, path)
    if k in _refs: return _refs[k]
    out = collections.defaultdict(list); ip = f'{WORK}/data/ileans/{pr}/{path}.ilean'
    if os.path.exists(ip):
        L = flines(pr, path); maps = {}
        for key, v in json.load(open(ip))['references'].items():
            kk = json.loads(key)
            if 'c' not in kk or not PROJ.match(kk['c'].get('m', '')): continue
            name = strip_private(kk['c']['n'])
            for r in v['usages']:
                if r[0] != r[2] or r[0] >= len(L): continue
                if r[0] not in maps: maps[r[0]] = u16map(L[r[0]])
                m = maps[r[0]]
                if r[3] < len(m): out[r[0]].append((m[r[1]], m[r[3]], name))
    _refs[k] = out; return out
def stmt_end(text):
    d = 0; i = 0; n = len(text)
    while i < n:
        c = text[i]
        if c in '([{⟨': d += 1
        elif c in ')]}⟩': d -= 1
        elif d <= 0 and text.startswith(':=', i): return i
        elif d <= 0 and text.startswith('\n  | ', i): return i
        i += 1
    return n
def region(M, name, pr):
    """[(line index, col from, col to)] of the statement of `name` in project pr, preceded by the file's `variable`s"""
    d = M[name]; path, l0, l1 = d['loc'][pr]; L = flines(pr, path); out = []
    body = '\n'.join(L[l0 - 1:l1])
    end = stmt_end(body) if d['kind'] in ('theorem', 'lemma') else len(body)
    words = set(re.findall(r"[^\W\d][\w']*", body[:end]))
    # the file's `variable` binders that the statement mentions (and instance binders about those)
    j = 0; groups = []
    while j < l0 - 1:
        if L[j].startswith('variable'):
            k = j + 1
            while k < l0 - 1 and L[k][:1] in (' ', '\t') and L[k].strip(): k += 1
            for q in range(j, k):
                for m in BINDER.finditer(L[q]): groups.append((q, m.start(), m.end(), m.group(0)))
            j = k
        else: j += 1
    used = set()
    for q, a, b, g in groups:
        names = set(re.findall(r"[^\W\d][\w']*", g.split(':')[0])) if ':' in g and g[0] != '[' else set()
        if names & words: used |= names; out.append((q, a, b))
    for q, a, b, g in groups:
        if g[0] == '[' and set(re.findall(r"[^\W\d][\w']*", g)) & used: out.append((q, a, b))
    out.sort()
    pos = 0
    for i in range(l0 - 1, min(l1, len(L))):
        ln = L[i]
        if pos >= end: break
        out.append((i, 0, min(len(ln), end - pos))); pos += len(ln) + 1
    return path, out
def sig(M, name, pr, depth=DEPTH):
    k = (name, pr, depth)
    if k in _sig: return _sig[k]
    _sig[k] = 'cycle'
    d = M[name]; path, reg = region(M, name, pr); L = flines(pr, path); R = frefs(pr, path); parts = [d['kind']]
    for i, a, b in reg:
        ln = L[i]; rs = sorted((x for x in R.get(i, ()) if a <= x[0] and x[1] <= b), key=lambda x: x[0]); p = a; buf = []
        for c0, c1, ref in rs:
            if c0 < p: continue
            buf.append(ln[p:c0])
            if ref == name: buf.append('⟦self⟧')
            elif depth <= 0: buf.append('⟦·⟧')
            elif ref in M and pr in M[ref]['loc']: buf.append('⟦' + sig(M, ref, pr, depth - 1) + '⟧')
            else:
                par, _, w = ref.rpartition('.')
                buf.append('⟦' + (sig(M, par, pr, depth - 1) if par in M and pr in M[par]['loc'] else '') + '.' + w + '⟧')
            p = c1
        buf.append(ln[p:b]); parts.append(''.join(buf))
    h = hashlib.sha1(re.sub(r'\s+', '', '\n'.join(parts)).encode()).hexdigest()[:16]
    _sig[k] = h; return h
def sigs(M, name, depth=DEPTH):
    return {sig(M, name, pr, depth) for pr in M[name].get('loc') or {}}
def text_sigs(M, name):
    """the text of the declaration alone, whitespace removed (for theorems up to the proof), per project copy"""
    d = M[name]; out = set()
    for pr, (path, l0, l1) in (d.get('loc') or {}).items():
        t = '\n'.join(flines(pr, path)[l0 - 1:l1])
        if d['kind'] in ('theorem', 'lemma'): t = t[:stmt_end(t)]
        out.add(hashlib.sha1(re.sub(r'\s+', '', t).encode()).hexdigest()[:16])
    return out
DEFKINDS = ('def', 'abbrev', 'structure', 'class', 'inductive', 'instance', 'opaque')
def find(pre, M, report=None):
    bycode = collections.defaultdict(list)
    for k, d in M.items(): bycode[d['orig'].split('.')[-1]].append(k)
    res = {}; conflicts = []; shallow_only = []
    for k in [k for k in pre if k in M]:
        c = M[k]['orig'].split('.')[-1]
        if not re.fullmatch(r'[a-zA-Z]\d{6}', c): continue
        oth = [x for x in bycode[c] if x != k and M[x]['kind'] == M[k]['kind']]
        if not oth: continue
        w = pre[k][0] if isinstance(pre[k], tuple) else pre[k]
        st = text_sigs(M, k); sk = None
        for x in oth:
            if x in pre and (pre[x][1] if isinstance(pre[x], tuple) else '') not in ('parallel', 'parallel-def'):
                continue
            if not (text_sigs(M, x) & st): continue                    # not even the same text
            if sk is None: sk = sigs(M, k)
            if sigs(M, x) & sk: tier = 'same'
            elif M[x]['kind'] in DEFKINDS: tier = 'parallel'           # a definition with the same text on different dependencies
            else: shallow_only.append((x, k, w)); continue             # a theorem whose proposition resolves differently
            if x in res and res[x][1] != w:
                if tier == 'same' and res[x][2] != 'same': res[x] = (k, w, tier)
                elif tier == res[x][2]: conflicts.append((k, w, x, res[x][1]))
            elif x not in res or (tier == 'same' and res[x][2] != 'same'): res[x] = (k, w, tier)
    if report is not None: report['same text only'] = shallow_only
    return sorted((x, k, w, t) for x, (k, w, t) in res.items()), conflicts
if __name__ == '__main__':
    M = load_master(); pre = dict(pickle.load(open(WORK + '/data/map-final.pkl', 'rb'))['pre'])
    old = {k: v for k, v in pre.items() if v[1] in ('parallel', 'parallel-def')}
    for k in old: del pre[k]
    rep = {}; r, c = find(pre, M, rep)
    print(len(old), 'names from the earlier rule;', sum(1 for x in r if x[3] == 'same'), 'same resolved statement;', sum(1 for x in r if x[3] == 'parallel'), 'parallel definitions;',
          len(rep['same text only']), 'theorems with the same text only (no name);', len(c), 'conflicts')
    for x in c[:10]: print('  conflict', x)
