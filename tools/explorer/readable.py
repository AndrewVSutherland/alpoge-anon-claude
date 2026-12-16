"""The readable edition's renaming, applied to text, names and positions.

The readable edition (readable-lean.tar.gz) is the original source with every coded
identifier fragment renamed (names/identifiers.tsv, with project- and module-scoped overrides
in names/scoped.tsv), every module P.Mnnnnn renamed per project (names/modules.tsv), and a few
leading indents changed (names/layout.tsv).  Its rebuild.py does this to whole files; this module
does exactly the same one line at a time, so that positions in the original files (declaration
ranges, .ilean references) can be carried over to the readable text: the renaming never changes
line numbers, only columns.  Everything replaced is ASCII, so a column shift is the same counted in
code points or in UTF-16 units; the conversions below only locate the replaced spans.
"""
import csv, hashlib, re
from collections import defaultdict
from functools import lru_cache

ATOM = re.compile(r"[A-Za-z_][A-Za-z_0-9']*")
MASK = re.compile(r"(?:[vwfoVWFO][0-9]{6}|E291425|n746359|m768693|e721402|p531163)(?![0-9])")
OLD_MODULE = re.compile(r"\b[PQR]\.M[0-9]{5}\b")
TOKEN = re.compile(OLD_MODULE.pattern + '|' + ATOM.pattern)
MASKED = re.compile(r"[vwfoVWFO][0-9]{6}(?![0-9])")


def _table(path):
    with open(path, newline='', encoding='utf-8') as f:
        yield from csv.DictReader(f, delimiter='\t')


class Edition:
    """The renaming of one project of the edition (names: the edition's names/ directory)."""

    def __init__(self, names_dir, project):
        self.project = project
        self.names, self.evidence = {}, {}
        for r in _table(f'{names_dir}/identifiers.tsv'):
            self.names[r['original']] = r['readable']; self.evidence[r['original']] = r['evidence']
        self.modules, self.module_evidence = {}, {}
        for r in _table(f'{names_dir}/modules.tsv'):
            if r['project'] == project:
                self.modules[r['original']] = r['readable']; self.module_evidence[r['original']] = r['evidence']
        self.layout = defaultdict(list)
        for r in _table(f'{names_dir}/layout.tsv'):
            self.layout[r['source_sha256']].append((int(r['line']), int(r['original_indent']), int(r['readable_indent'])))
        self.scopes = defaultdict(dict)
        for r in _table(f'{names_dir}/scoped.tsv'):
            self.scopes[r['project'], r['module']][r['original']] = r['readable']

    def module(self, m):
        return self.modules.get(m, m)

    def overrides(self, module):
        return tuple(sorted({**self.scopes.get((self.project, '*'), {}), **self.scopes.get(('*', module), {}),
                             **self.scopes.get((self.project, module), {})}.items()))

    @lru_cache(maxsize=None)
    def _renamer(self, overrides):
        rep = dict(overrides); names = self.names

        def frag(m):
            raw = m[0]
            if raw in rep: return rep[raw]
            if raw in names: return names[raw]
            r = rep.get(raw.lower(), names.get(raw.lower()))
            if r is None: return raw
            return r[:1].upper() + r[1:] if raw[:1].isupper() else r     # as in rebuild.py

        @lru_cache(maxsize=None)
        def atom(a):
            return MASK.sub(frag, a)
        return atom

    def renamer(self, module):
        """Atom renaming in effect in the original module `module`."""
        return self._renamer(self.overrides(module))

    def name(self, n, module):
        """Readable spelling of a constant name declared in (original) module `module`."""
        atom = self.renamer(module)
        n = OLD_MODULE.sub(lambda m: self.module(m[0]), n)
        return ATOM.sub(lambda m: atom(m[0]), n)

    def name_evidence(self, n):
        """Evidence for the readable spelling of the last component of an original name."""
        last = n.rsplit('.', 1)[-1]
        m = MASKED.fullmatch(last) or MASK.fullmatch(last)
        return self.evidence.get(m[0]) if m else None

    def file(self, module, text):
        """Readable text of an original file, and per line the spans replaced:
        a list of (orig_start, orig_end, new_start, new_end) in code points."""
        atom = self.renamer(module)
        edits = {ln: (a, b) for ln, a, b in self.layout.get(hashlib.sha256(text.encode()).hexdigest(), [])}
        out, spans = [], []
        for k, line in enumerate(text.split('\n')):
            pieces, sp, p, q = [], [], 0, 0
            shift = 0
            if k + 1 in edits:
                a, b = edits[k + 1]
                if len(line) - len(line.lstrip(' ')) != a: raise ValueError(f'{module}: unexpected indent on line {k + 1}')
                pieces.append(' ' * b); sp.append((0, a, 0, b)); p = a; q = b
            for m in TOKEN.finditer(line, p):
                tok = m[0]
                new = self.module(tok) if OLD_MODULE.fullmatch(tok) else atom(tok)
                if new == tok: continue
                pieces.append(line[p:m.start()]); q += m.start() - p
                pieces.append(new); sp.append((m.start(), m.end(), q, q + len(new)))
                q += len(new); p = m.end()
            pieces.append(line[p:])
            out.append(''.join(pieces)); spans.append(sp)
        return '\n'.join(out), spans


def _u16_index(s):
    """Map from UTF-16 offset to code point offset, for a line with astral characters."""
    idx, u = [], 0
    for k, ch in enumerate(s):
        idx.append(k)
        if ord(ch) > 0xFFFF: idx.append(k); u += 2
        else: u += 1
    idx.append(len(s))
    return idx


def _cp_to_u16(s, c):
    return c + sum(1 for ch in s[:c] if ord(ch) > 0xFFFF)


class LineMap:
    """Column map from an original line to its readable form."""

    def __init__(self, orig, new, spans):
        self.orig, self.new, self.spans = orig, new, spans
        self.astral_o = any(ord(ch) > 0xFFFF for ch in orig)
        self.astral_n = any(ord(ch) > 0xFFFF for ch in new)

    def cp(self, c, end=False):
        """Code point column c of the original line -> column of the readable line.  A column
        inside a replaced span goes to the start of its replacement (to the end with end=True)."""
        d = 0
        for a, b, x, y in self.spans:
            if c <= a: break
            if c < b: return y if end else x
            d = y - b
        return c + d

    def u16(self, c, end=False):
        if not self.spans: return c
        if self.astral_o:
            idx = _u16_index(self.orig); c = idx[min(c, len(idx) - 1)]
        r = self.cp(c, end)
        return _cp_to_u16(self.new, r) if self.astral_n else r
