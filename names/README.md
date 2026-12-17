# Name tables

The tables in this directory record how the release's coded names became the names in [`projects/`](../projects/).
The chain has four steps: the release is rendered in the readable edition's words, the files are moved to a first
layout, the edits are made (see [`edits/EDITS.md`](../edits/EDITS.md)), and the final names and paths are applied.
[`tools/check_final.py`](../tools/check_final.py) runs the whole chain from the release and these tables and compares
the result with `projects/`, without building anything. All tables are tab-separated with a header line; a project
is named as in the release (`project-01`, …, `project-zeros`, `project-zilber-pink`), and
[`tools/projects.tsv`](../tools/projects.tsv) gives its directory in this repository.

**`identifiers.tsv`** (282,317 rows; step 1, the edition's words). Columns `original`, `readable`, `evidence`. The
readable edition's dictionary: each code of the release (`w701488`, `v832321`, …, and a few special codes
such as `E291425`) and the machine-made word that replaces it wherever it occurs inside an identifier (capitalised
where the code is). `evidence` says what the word was taken from (for example `signature`, `local role`,
`context`, `published equality`). Most of these words were inferred by machine, from a declaration's
signature or a variable's role; the names chosen deliberately are those in `renames.tsv`.

**`scoped.tsv`** (23 rows; step 1). Columns `project`, `module`, `original`, `readable`. Overrides of
`identifiers.tsv` for one project (`module` is `*`), for one release module in every project (`project` is `*`), or
for one module of one project.

**`modules.tsv`** (100,345 rows; step 1). Columns `project`, `original`, `readable`, `evidence`. For each project,
each release module (`P.M00010`) and its module name in the readable edition. The edition named modules project by
project, so one release module can have different names here in different projects.

**`layout.tsv`** (38 rows; step 1). Columns `source_sha256`, `line`, `original_indent`, `readable_indent`. Lines whose
leading indentation the edition changes, because Lean's layout rules depend on columns and the renaming changes
the width of names: the release file is identified by the SHA-256 of its text, `line` counts from 1, and the
indentation changes from `original_indent` to `readable_indent` spaces.

**`directory-layout.tsv`** (39,494 rows; step 2, the first layout). Columns `edition`, `new`. Each module name of
the readable edition and the module it became in the first layout, made by
[`tools/cluster_all.py`](../tools/cluster_all.py) and [`tools/relayout.py`](../tools/relayout.py). The 26 edited files
in [`edits/base/`](../edits/base/) (step 3) are at their paths in this layout.

**`renames.tsv`** (2,330 rows; step 4, the final names, and step 5). Columns `release_name` (the qualified name in the release,
which identifies the declaration, namespace or field), `kind`, `name` (the new last component), `qualified_name`
(the new qualified name), `basis`, `confidence`, `differs_between_projects` and `description`. These are the names
chosen deliberately; every name not in the table keeps the dictionary's word. `basis` says where a name comes from:
`Read from the source` (1,157 rows), `Published statements` (504), `First review` (216), `Same word and statement`
(138), `Changed after the second check` (65), `Second review` (62), `Follows the first framework version` (27),
`Decided after review` (18), `Parallel definition` (6), `Inherited word replaced` (137, step 5 of
[How this edition was made](../README.md#how-this-edition-was-made)). `differs_between_projects` is empty when the declaration
reads the same in every project that has it; otherwise it gives the groups of projects that share one version (for
example `14 projects | zeros`). The descriptions are editorial summaries, written and checked against the source by
Claude readers; they are not the authors', and the Lean text is the authority. No docstrings or comments were added
to the Lean files. Some descriptions still spell a name as it was before the final renaming.

**`final-modules.tsv`** (35,420 rows; step 4). Columns `release_module`, `path`, `projects`, `used_by_all_56_proofs`.
Each distinct `P`, `Q` and `R` module of the release, its path under `src/` in every project that contains it, the
number of such projects, and `yes` if all 56 proofs use it. A shared path does not mean the same text in every
project. Earlier steps: `modules.tsv` and `directory-layout.tsv`.

**`directories.tsv`** (951 rows; step 4). Columns `directory`, `confidence`, `description`. Directories of the final
layout below the roots `P/`, `Q/` and `R/`, with a description of what their files contain; 11 of the 962 such
directories, among them `P/Framework/`, have no row. Directories were formed from the import graph, so many of them
mix topics.

**`occurrences/`** (step 4). One file per project, `<project>.jsonl.gz`: the replacements that turn each file of the
tree after step 3 into the file in `projects/`. Each line is a JSON array `[module, final_module, lines]` for one
file: `module` is its module name after step 3 (first layout), `final_module` its module name in `projects/`, and
`lines` an object whose keys are line numbers counted from 0 (as strings) and whose values are arrays
`[shift, col₁, len₁, text₁, col₂, len₂, text₂, …]`. Each triple replaces the `len` characters starting at
character `col` of the line (columns count Unicode code points in the line before any replacement; the spans are in
increasing order and do not overlap) by `text`. Then, if `shift` is positive, that many spaces are put at the start
of the line, and if it is negative, that many characters are removed from its start. A file that has no line in its
project's record keeps its module name and text. The function `apply` in
[`tools/check_final.py`](../tools/check_final.py) applies a record. For example, in `project-12.jsonl.gz`,

```json
["P.AbcPolynomialMethod.AffineHeights.AffineHeight2","P.AbcPolynomialMethod.WittGroupRepresentations.AffineHeight",{"1":[0,14,59,"P.AbcPolynomialMethod.WittCoordinatePolynomials.DepRestrictSupport"],"6":[0,10,54,"ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials"],"68":[0,4,54,"ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials"]}]
```

moves that file and replaces a module name in its second line and a namespace name in its 7th and 69th lines.

**`unimported-files.tsv`** (154 rows). Columns `project`, `file`. The Lean files that no proof file imports. Lean
recorded no references for them in the builds from which the names were applied, so the final names were applied
to them from the text alone. See [`VERIFICATION.md`](../VERIFICATION.md#files-that-no-proof-file-imports) for how
they are built and checked.
