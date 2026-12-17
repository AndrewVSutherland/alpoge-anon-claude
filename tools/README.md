# Tools

The scripts that produced this repository from the release, and the explorer's data from builds of it. They are
included for the record; paths are given on the command line (except in `final/`).

| Script | |
| --- | --- |
| `edition/rebuild.py` | the readable edition's own tool: renames the release, or reverses the renaming (byte for byte) |
| `edition/readable.py` | the same renaming, one line at a time (used to carry positions over, and by the scripts below) |
| `make_tree.py` | builds the readable projects from the edition and the edited release (the edits carried over by renaming) |
| `cluster_all.py` | clusters the import graph of all projects into areas and groups (the directory layout) |
| `relayout.py` | moves the files to the layout and rewrites every module name (`import`, `open private … from`) |
| `check_tree.py` | renders every Lean file of the release and compares it with a tree of projects, writing the differences as a patch; run on the tree before the final renaming (the first version of this repository's `projects/`), it wrote `edits/edits.patch` |
| `check_final.py` | renders every Lean file of the release in the edition's words and the first layout, substitutes the edited files (`edits/base/`), applies the recorded final names (`names/occurrences/`) and compares the result with `projects/`, without building anything |
| `fix_inherited_words.py` | step 5: applies the rows of `names/renames.tsv` with basis `Inherited word replaced` to `projects/` and `names/occurrences/` without a build. References come from the explorer's dependency graphs (`explorer/data/views/*/graph.json.gz`) and Lean's name resolution (enclosing namespaces, `open`), and possible local names, structure fields and named arguments are left alone; every changed line is checked against its occurrence record. `fix_inherited_words.py <repo> [--review]` reports what it would change and lists any occurrence it cannot decide (exit status 1); `--write` writes the files |
| `final/` | the scripts of the final renaming (names applied per occurrence from the positions Lean records, and the final layout); they read working data that is not in this repository, see [`final/README.md`](final/README.md) |
| `extras/` | for the theorems outside the 41 published statements: per project, a Lean file that prints the statement and the axioms of each, and its output from the final verification run |
| `projects.tsv` | the release's project names and this repository's directory names |
| `explorer/` | the explorer's data: `Extract.lean` (run inside a built project) dumps every constant with its dependencies; `build_data.py`, `build_views.py`, `build_graph.py`, `metrics.py` turn that into the per-statement views; `build_index.py` writes the landing page; `build_usage.py` writes which proofs use each file and declaration, for the atlas and the “across all the proofs” lists; `build_names.py` writes the chosen names' descriptions for the inspector; `orig_names.py` mapped names back to the release for the first version of this repository (for the final names, `final/orig_names_final.py`) |

`names/directory-layout.tsv` records the first layout's module moves (readable edition module → module in the first
layout); the area and group names in it were chosen by reading the declarations of each group.
`names/final-modules.tsv` gives the final path of each release module; see [`names/README.md`](../names/README.md).
