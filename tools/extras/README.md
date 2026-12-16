# The further theorems: statements and axioms

One file per project that proves theorems outside the 41 published statements (see "Further theorems in the source"
in the top-level README). `<project>.lean` imports the modules that hold them and, for each, runs `#check` (which
prints its statement as Lean sees it) and `#print axioms`; `<project>.txt` is the output, from the builds of the
final verification run (16 December 2026).

To run one again, in a built project:

    cd projects/<project> && lake env lean ../../tools/extras/<project>.lean

All 61 theorems (69 lines, since some are in several projects) depend on exactly `propext`, `Classical.choice` and
`Quot.sound`.
