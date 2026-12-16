# The 41 published statements

These are the statements the proofs in this repository prove. Levent Alpöge announced them on 7 December 2026 and
published them as Lean files at <https://alpo.ge/statements_only.tar.gz>.

- [`statements_only.tar.gz`](statements_only.tar.gz): the archive as downloaded, unchanged
  (SHA-256 `8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796`).
- `X.lean` (41 files): the archive's contents, unchanged. Each file defines `X.Statement : Prop`, sometimes as a
  conjunction of named parts, and ends with the placeholder `theorem statement : Statement := sorry`.

**How they were used.** For each proof file `projects/*/src/Statements/XProved*.lean`, the verification
([`VERIFICATION.md`](../VERIFICATION.md)) built its *challenge* from the file `X.lean` here, with only the
placeholder line removed, and then stated the theorem(s) to be proved itself. The checkers compared each proof against
that challenge, so what was verified is relative to these files, not to the copies inside the projects.

**The copies inside the projects.** Each project has its own copy of the statement files it uses, in
`projects/*/src/Statements/X.lean`, as part of the proof's source. Every copy is the file here with lines deleted and
nothing added or changed: the placeholder line `theorem statement : Statement := sorry` and one blank line; the copy
of `LangSilvermanConjecture.lean` in `01-torsion-lang-silverman-shafarevich` also lacks one more blank line
(line 154 here). Files named `XDefinitions.lean` there are part of the proofs, not
published statements.
