# The final renaming

The scripts that applied the final names and the final layout (step 4 of “How this edition was made” in the
[README](../../README.md#how-this-edition-was-made)), copied unchanged from the working directory in which they ran.
They are included for the record and do not run from this repository: they read working data that is not in it (the
`.ilean` files of a build of the tree before the final renaming, a frozen copy of that tree, the readers' proposals
and intermediate tables), at absolute paths of that working directory, and `merge.py` also imports a module of the
working directory (`layers.py`) that is not included. What they produced is in [`names/`](../../names/README.md)
and `projects/`; [`tools/check_final.py`](../check_final.py) checks that result from the release and the tables in
`names/` alone.

| Script | |
| --- | --- |
| `common.py` | shared paths and loaders |
| `merge.py` | merges all sources of names into one map (qualified prefix → new word) and checks it, among other things for collisions |
| `parallel.py` | the same-statement rule: a declaration that has the same release word as a named declaration and the same statement, once every reference to a constant of the project is resolved, gets the same name |
| `rename.py` | the per-file renamer: for every reference that Lean recorded in the `.ilean` files, with its position, replaces the components of the name that the map changes; handles syntactically what Lean records no reference for (`namespace`, `end`, `open`, `export`, section labels, structure fields used as local names, notation and macro bodies), and, where a new spelling would otherwise resolve differently, writes more of its namespace (or `_root_.` for a Mathlib name) |
| `run_project.py` | runs `rename.py` on every file of one project; needs the `.ilean` files of a build of the tree before the final renaming; with `--record`, writes that project's record of replacements (`names/occurrences/`) |
| `layout2.py` | the final layout: one path per release module, the same in every project; the `P` modules used by all 56 proofs clustered afresh into `P/Framework/<Area>/<Group>/`; file names |
| `apply_layout.py` | reads the names chosen for the areas and groups of `P/Framework/`, runs `layout2.py` and writes the per-project module maps |
| `check_shape.py` | checks that every renamed file differs from the file it came from only in identifier spellings (apart from the indentation of continuation lines and a space after `∂`) |
| `gen_names.py` | writes `names/renames.tsv`, `names/final-modules.tsv` and `names/directories.tsv`, and copies the records of replacements to `names/occurrences/` |
| `patch_unbuilt.py` | the three corrections in files that no proof file imports, added to the records of replacements (see `VERIFICATION.md`) |
| `orig_names_final.py` | for the explorer: the release name of every constant of a final build, matched with the constants of the build of the edited release by name and, for names that Lean generates, by position; reports every constant that does not match in kind, file or lines |
| `edited_final.py` | for the explorer: the final paths of the files edited after the release |
