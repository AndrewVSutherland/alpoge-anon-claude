# Bridges to Formal Conjectures statements

Short Lean files that prove statements of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
(commit `dafc97c4`) from further theorems of this repository, taken as hypotheses. Each file imports only Mathlib
(Lean v4.34.1 and the Mathlib the proofs use), contains a copy of the Formal Conjectures declarations concerned
under the namespace `FC` (a theorem stated there with `sorry` becomes a `def … : Prop`), a copy of the standalone
statement from [`../statements/`](../statements/) with its SHA-256, and theorems of the form
`(h : X.Statement) : <the Formal Conjectures statement>`. No file contains `sorry`, and each ends with
`#print axioms`, which reports only `propext`, `Classical.choice` and `Quot.sound` (see the `.log` next to each
file; hashes in `bridges.sha256`).

A bridge relates statements. It is not a check of any proof: it says that whoever holds a checked proof of the
hypothesis also has the conclusion. The hypotheses are the standalone statements of the further theorems;
[`VERIFICATION.md`](../../VERIFICATION.md#the-further-theorems) says what was checked for those. The Formal
Conjectures statements were compiled against the proofs' Mathlib, not against the Mathlib that Formal Conjectures
pins; where a copied declaration needed an adjustment for that, the file's header says so.

**The Formal Conjectures statement itself, or its negation where it is stated as the opposite question**

| File | Hypothesis | Conclusion |
| --- | --- | --- |
| `BuchiBridge.lean` | `BuchiProblem` | `Buchi.buchi_problem` |
| `ErdosUlamBridge.lean` | each of the six `RationalDistanceSets…` statements | the negation of `ErdosUlamProblem.erdos_ulam_problem` (no dense subset of the plane has all distances rational) |
| `ErdosUlamBridge.lean` | `RationalDistanceSetsGeneralPosition` and its variant | the negations of `Erdos212.erdos_212` and `Erdos213.erdos_213`, with the same size bound for integer distances |
| `ErdosUlamBridge.lean` | the four `…LineOrCircle…` and `…NearLineOrCircle…` statements | `erdos_ulam_problem.variants.solymosi_de_zeeuw` |
| `SquarefreeGapsBridge.lean` | `ExplicitAbcConsequences` (part 1) | `Erdos208.erdos_208.parts.i`; `Erdos145.erdos_145` |
| `SquarefreeShortIntervalsBridge.lean` | `SquarefreeInShortIntervals` | `Erdos208.erdos_208.parts.i` |
| `PowerfulPartsBridge.lean` | `ExplicitAbcConsequences` (part 2) | `Erdos367.erdos_367.parts.i`; `Erdos935.erdos_935.parts.i` |
| `FactorialBridge.lean` | `ExplicitAbcConsequences` (parts 6 and 9) | `Erdos393.erdos_393`; the negation of `erdos_393.variants.infinitely_often_one`; `Erdos977.erdos_977.variants.factorial` |
| `PowerFreeBridge.lean` | `PowerFreeValuesDyadic` | `Erdos978.erdos_978.parts.ii`, `.parts.iii` and `.variants.sub_two` |
| `ManyTermAbcBridge.lean` | `ManyTermAbc` (used for three terms over ℚ) | `ABC.abc`, `abc.variants.lt_constant_mul`, `abc.variants.quality` |

**Partial results: a bound or a restricted range, not the Formal Conjectures statement**

| File | Hypothesis | What is proved |
| --- | --- | --- |
| `GoormaghtighBridge.lean` | `GoormaghtighEquation` | every Goormaghtigh number is at most one explicit number, so there are finitely many; `Goormaghtigh.goormaghtigh_conjecture` itself (exactly two) is not reached |
| `FactorialBridge.lean` | `ExplicitAbcConsequences` (part 9) | Brocard's problem (`Erdos398.erdos_398`): every n with n! + 1 a square lies below an explicit bound, so the statement is equivalent to a finite search |
| `PowerfulPartsBridge.lean` | `ExplicitAbcConsequences` (part 5) | `Erdos366.erdos_366` and its weaker variant: every solution lies below an explicit bound |
| `PerfectPowerProgressionBridge.lean` | `PerfectPowerProgressions` | `Erdos672.erdos_672`: every counterexample with (k, l) ≠ (4, 2) has all its parameters below an explicit bound |
| `FermatCatalanBridge.lean` | `FourTermMixedExponents` | Fermat–Catalan with all exponents at least 7: every term is at most 12^(ack 13 29), so finitely many solutions; the Darmon–Granville variant for exponents at least 7; Beal's conjecture for exponents at least 7 and C^z beyond that bound |

To reproduce: in a Mathlib checkout at the proofs' commit, with its cache, `lake env lean BuchiBridge.lean`.
