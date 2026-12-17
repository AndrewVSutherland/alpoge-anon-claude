# Verification

Every project of this repository was built from scratch and every proof in it checked by several independent proof
checkers, on 16 December 2026. All 448 checks of the 59 target theorems, and all 50 whole-closure replays, pass.
The 60 standalone statements of [further theorems](#the-further-theorems) passed the same eight checks (480 checks).
The full record, with every log and the exports, is at <https://math.mit.edu/~drew/alpoge-anon-claude/>.

## What was checked

**Inputs.** Each project was built from this repository's own files: an archive of its directory, whose git tree
is in the table below. Each run recorded the SHA-256 of every file of the project before the build and again after
it. For every project the tree built is the tree in this repository (`git rev-parse HEAD:projects/<directory>`)
and every recorded hash is that of the repository's file. Lean v4.34.1 and Mathlib d13f23b
(`lake exe cache get`), nothing else; the build ran offline in a sandbox.

| Project | Git tree built |
| --- | --- |
| `01-torsion-lang-silverman-shafarevich` | `a2da5edda9586f072e021c896a6cf68c02025791` |
| `02-sharp-mordell-faltings-bmy` | `7e1046593ba464bc8f4fc31a18a2f25d5b62285d` |
| `03-effective-mordell-skolem-ridout` | `d6796f1b02a0fef9ec7dff6846793e9f520e9df3` |
| `04-bombieri-lang-heights-hypersurfaces` | `9f5963244e0565a605847e7e0b93420f39ef6659` |
| `05-szpiro-fueter-polya-faltings-cosets` | `9f64bc116d3056bb3ef6e06b9e697365aecb102b` |
| `06-vojta` | `8f75ef2b2a963aa16e3e219455b499b09801ba9b` |
| `07-polynomial-values` | `ff1bad0dc3ab1124f24eb8b8d5a09ba90a0f5596` |
| `08-uniform-mordell-count` | `31c08de8ac7a3eaf8e8f37950edbede418fe12c2` |
| `09-bombieri-lang-heights-explicit` | `832922a3a855879b33c74a9d8130fc73ffc010b6` |
| `10-szpiro-over-rationals` | `2c0367695765de507307cacc042271e135542781` |
| `11-abc-roth-subspace-class-groups` | `c59dd96eff422c720546b70d35812fba382bbbe2` |
| `12-four-term-equation` | `e40b14cbefa8127a2b3097fe6945a6e48e8b2cbc` |
| `13-abc-number-fields` | `d40e93e438ffa04848b72e1081cb70e186f9601d` |
| `14-l-function-zeros` | `4f24903fd2e77f2bff4f25b3962ad7f12ed91552` |
| `15-zilber-pink` | `a18264d615bdac2a63eab4bd21a5875026b7bc3d` |

**Targets.** For each proof file `Statements/XProved*.lean`, a *challenge* file was made of the statement file `X`
published on 7 December 2026 ([`statements/X.lean`](statements/)), unchanged except that its placeholder
`theorem statement : Statement := sorry` is removed, followed by the theorem(s) the proof file proves, stated with the proof's own
names and left unproved: 59 target theorems in 56 proof files, proving the 41 published statements (some in parts).

**Checks, for every target** (on exports of the challenge and of the solution):

| Check | |
| --- | --- |
| con-leche `--compare` | the solution proves exactly the challenge's statements, from the standard axioms only |
| con-ron `--compare` | likewise, by an independent checker |
| con-leche, con-ron | type-check the whole solution export |
| nanoda | type-checks the whole solution export (bundled with Lean v4.36.0) |
| Lean default kernel | `leanchecker --from-export` (Lean v4.36.0) on the solution export |
| Lean paranoid kernel | `leanchecker-paranoid` on the solution export |
| judge | `lake comparator` (Lean v4.36.0), with Lean paranoid, nanoda, con-leche and con-ron as external kernels |

**Whole-closure replays, for every project:** the environment of the proof files (with everything they import,
Mathlib included) replayed from the compiled files by Lean v4.34.1's kernel (`leanchecker --fresh`) and by
lean4lean (built with Lean v4.34.1); one replay per proof file where the proof files of a project cannot be
imported together (the release declares some names in two modules that no proof imports together).

The runs used 192-core machines (AMD EPYC 9R45; 9R14 for projects 02, 05, 09, 12 and 13), with one to five
projects on a machine, and an unlimited process stack for every checker. The exports, logs and per-file hashes of every run are kept separately; every export
was checked, after copying, against the hash recorded when it was written.

**The further theorems** are treated in [their own section](#the-further-theorems).

## Results

✓: exit 0 (accepted). Build: wall-clock time of the full build on 192 cores, and the number of error lines.

| Project | Build | Proof file | con-leche | con-leche-compare | con-ron | con-ron-compare | nanoda | lean-default | lean-paranoid | judge | Replays |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 01-torsion-lang-silverman-shafarevich | 54 min, 0 errors | BombieriLangConjectureProvedB | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | LangSilvermanConjectureProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | ShafarevichVarietiesProvedA | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | ShafarevichVarietiesProvedB | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | SzpiroConjectureSharpProvedF | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | TorsionConjectureProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
| 02-sharp-mordell-faltings-bmy | 52 min, 0 errors | AbcInequalityRelativeProvedB | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | BogomolovMiyaokaYauProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | EffectiveFaltingsProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | EffectiveShafarevichProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | SharpMordellConjectureProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
| 03-effective-mordell-skolem-ridout | 42 min, 0 errors | EffectiveMordellProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | EffectiveMordellSharpProvedA | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | EffectiveRidoutProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | ErdosSzemerediProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | FueterPolyaExplicitProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | HeightConjectureProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | SkolemPositivityProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | SkolemProblemProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | UniformMordellCountSharpProvedC | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
| 04-bombieri-lang-heights-hypersurfaces | 40 min, 0 errors | BombieriLangHeightsProvedA | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | BombieriLangHypersurfaceProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | SerreUniformityQuestionProvedWB | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | UniformBombieriLangProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
| 05-szpiro-fueter-polya-faltings-cosets | 34 min, 0 errors | BombieriLangConjectureProvedA | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | BombieriLangHeightsProvedC | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | EffectiveFaltingsCosetsProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | FueterPolyaConjectureProvedB | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | SzpiroConjectureProvedA | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
| 06-vojta | 31 min, 0 errors | EffectiveMordellSharpProvedB | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | SerreUniformityQuestionProvedWA | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | VojtaConjectureProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
| 07-polynomial-values | 28 min, 0 errors | FueterPolyaConjectureProvedA | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | PolynomialValuesProvedA | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | PolynomialValuesProvedB | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | SerreUniformityQuestionProvedWD | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
| 08-uniform-mordell-count | 22 min, 0 errors | SerreUniformityQuestionProvedWC | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | UniformMordellCountProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | UniformMordellCountSharpProvedM | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
| 09-bombieri-lang-heights-explicit | 21 min, 0 errors | BombieriLangHeightsProvedD | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| 10-szpiro-over-rationals | 18 min, 0 errors | SzpiroConjectureProvedB | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | SzpiroConjectureSharpProvedQ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
| 11-abc-roth-subspace-class-groups | 16 min, 0 errors | AbcInequalityRationalsProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | ClassGroupsAndFieldsProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | EffectiveRothProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | EffectiveSubspaceProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | MordellPlaneCurvesProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
| 12-four-term-equation | 17 min, 0 errors | FourTermEquationProvedA | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| 13-abc-number-fields | 18 min, 0 errors | AbcInequalityFieldsProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | AbcInequalityRelativeProvedA | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
| 14-l-function-zeros | 29 min, 0 errors | ArtinHolomorphyProved | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | DedekindConjectureProvedC | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | DedekindConjectureProvedE | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
|  |  | ExtendedRiemannHypothesisProvedB | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |
| 15-zilber-pink | 46 min, 0 errors | ZilberPinkConjectureProvedC | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  |  | ZilberPinkHeightsProvedC | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |  |

## The further theorems

The README lists 62 theorems that the source proves outside the 41 published statements
([Further theorems in the source](README.md#further-theorems-in-the-source)). 61 of them lie in modules that the
proof files of their projects import, so the builds and the whole-closure replays above cover them, and
`#print axioms` in the built projects shows that each depends only on `propext`, `Classical.choice` and
`Quot.sound` ([`tools/extras/`](tools/extras/)). The other one, the abc conjecture in its classical form, is the
theorem of project 15's root file `Main.lean`, which no proof file imports; it is compiled in the run of
project 15 (see [Files that no proof file imports](#files-that-no-proof-file-imports)).

For 60 of the 62 [`further/`](further/) has a standalone statement over Mathlib alone, a challenge and a
bridge that proves the challenge from the source's theorem. For each, the statement was compiled against Mathlib
alone and the bridge against the built project, with the options the lakefile gives the project's `Statements`
library; `#print axioms` of each bridge theorem shows the three standard axioms only.

The eight per-target checks of [What was checked](#what-was-checked) were then run on them as on the published
statements: the challenge compiled against the pristine Mathlib and exported; the bridge compiled in a copy of
the built project and exported; and the two exports checked by the same eight checkers. The whole-closure replays
were not repeated; for the 61 theorems in modules that the proof files import, the replays of their projects
already cover the source's proof. All 60 have been
through these checks, and all 480 checks pass.

For the 13 statements of project 01, nanoda was run on one thread instead of 32. With several threads it stops
with a stack overflow in a worker thread on three of the exports (`UniformPreperiodicPoints`, `UniformSmallPoints`,
`DynamicalHeightGap`): its worker threads have a fixed stack, while with one thread it checks on its main stack,
which is unlimited in these runs. For those three statements `lake comparator`, which starts nanoda itself (with
four threads), stopped for the same reason in its first run, after its other kernels had accepted. It was run again
with nanoda started on one thread and nothing else changed, and passed; the logs of both runs are with the other
logs on the verification site.

| Project | Statement | con-leche | con-leche-compare | con-ron | con-ron-compare | nanoda | lean-default | lean-paranoid | judge |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 01-torsion-lang-silverman-shafarevich | [`AbelianVarietyEndomorphismRings`](further/statements/AbelianVarietyEndomorphismRings.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`AbelianVarietyPeriodData`](further/statements/AbelianVarietyPeriodData.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`DynamicalHeightGap`](further/statements/DynamicalHeightGap.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`EllipticTorsionPolynomialBound`](further/statements/EllipticTorsionPolynomialBound.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`HeightGapFromSmallPoints`](further/statements/HeightGapFromSmallPoints.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`HeightGapProjectiveLine`](further/statements/HeightGapProjectiveLine.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`PreperiodicFromSmallPoints`](further/statements/PreperiodicFromSmallPoints.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`PreperiodicPointsProjectiveLine`](further/statements/PreperiodicPointsProjectiveLine.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`RamanujanSystemTranscendence`](further/statements/RamanujanSystemTranscendence.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`ResolutionOfSingularities`](further/statements/ResolutionOfSingularities.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`SmallPointsProjectiveLine`](further/statements/SmallPointsProjectiveLine.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`UniformPreperiodicPoints`](further/statements/UniformPreperiodicPoints.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`UniformSmallPoints`](further/statements/UniformSmallPoints.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| 03-effective-mordell-skolem-ridout | [`IntegralPointsNumberFields`](further/statements/IntegralPointsNumberFields.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`RationalDistanceSetsGeneralPosition`](further/statements/RationalDistanceSetsGeneralPosition.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`RationalDistanceSetsLineOrCircle`](further/statements/RationalDistanceSetsLineOrCircle.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`RationalDistanceSetsNearLineOrCircle`](further/statements/RationalDistanceSetsNearLineOrCircle.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| 05-szpiro-fueter-polya-faltings-cosets | [`AnchoredRationalDistance`](further/statements/AnchoredRationalDistance.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`AnchoredRationalDistanceHeight`](further/statements/AnchoredRationalDistanceHeight.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`AsymptoticFermat`](further/statements/AsymptoticFermat.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`AsymptoticFermatCoefficients`](further/statements/AsymptoticFermatCoefficients.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`BuchiMultiplicationDefinable`](further/statements/BuchiMultiplicationDefinable.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`BuchiProblem`](further/statements/BuchiProblem.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`BuchiSquaringDefinable`](further/statements/BuchiSquaringDefinable.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`CubicSquareProgressions`](further/statements/CubicSquareProgressions.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`EllipticPrimitiveDivisors`](further/statements/EllipticPrimitiveDivisors.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`ExplicitAbcConsequences`](further/statements/ExplicitAbcConsequences.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`GoormaghtighEquation`](further/statements/GoormaghtighEquation.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`IntegralMultiples`](further/statements/IntegralMultiples.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`MonicPowerValues`](further/statements/MonicPowerValues.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`PerfectPowerProgressions`](further/statements/PerfectPowerProgressions.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`PowerFreeValuesBoxes`](further/statements/PowerFreeValuesBoxes.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`PowerFreeValuesDyadic`](further/statements/PowerFreeValuesDyadic.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`PowerFreeValuesPowerSaving`](further/statements/PowerFreeValuesPowerSaving.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`PowerFreeValuesShortIntervals`](further/statements/PowerFreeValuesShortIntervals.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`PowerfulValues`](further/statements/PowerfulValues.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`SIntegralMultiples`](further/statements/SIntegralMultiples.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`SeparableSquareValues`](further/statements/SeparableSquareValues.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`SquareValues`](further/statements/SquareValues.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`SquarefreeInShortIntervals`](further/statements/SquarefreeInShortIntervals.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`SquarefreeShortIntervals`](further/statements/SquarefreeShortIntervals.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`SquarefreeValuesAtPrimes`](further/statements/SquarefreeValuesAtPrimes.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| 07-polynomial-values | [`FreyMazurNumberFields`](further/statements/FreyMazurNumberFields.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`FreyMazurRationals`](further/statements/FreyMazurRationals.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`IntegralPointsCount`](further/statements/IntegralPointsCount.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`SIntegralPointsCount`](further/statements/SIntegralPointsCount.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`SerreUniformityAndFreyMazur`](further/statements/SerreUniformityAndFreyMazur.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| 08-uniform-mordell-count | [`RationalDistanceSetsGeneralPositionVariant`](further/statements/RationalDistanceSetsGeneralPositionVariant.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`RationalDistanceSetsLineOrCircleVariant`](further/statements/RationalDistanceSetsLineOrCircleVariant.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`RationalDistanceSetsNearLineOrCircleVariant`](further/statements/RationalDistanceSetsNearLineOrCircleVariant.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| 11-abc-roth-subspace-class-groups | [`ManyTermAbc`](further/statements/ManyTermAbc.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| 12-four-term-equation | [`FourTermMixedExponents`](further/statements/FourTermMixedExponents.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`LowGenusFermatCurves`](further/statements/LowGenusFermatCurves.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`OcticEqualSums`](further/statements/OcticEqualSums.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`PlaneOcticGeometry`](further/statements/PlaneOcticGeometry.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`SevenFullHeights`](further/statements/SevenFullHeights.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`SevenFullSums`](further/statements/SevenFullSums.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| 14-l-function-zeros | [`ArtinGeneralizedRiemannHypothesis`](further/statements/ArtinGeneralizedRiemannHypothesis.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
|  | [`ArtinRegularizedHolomorphy`](further/statements/ArtinRegularizedHolomorphy.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| 15-zilber-pink | [`AbcConjecture`](further/statements/AbcConjecture.lean) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |

## Files that no proof file imports

154 of the 100,481 Lean files are not imported by any proof file
([`names/unimported-files.tsv`](names/unimported-files.tsv)):

* 137 library files, 117 in project 14 and 20 in project 15, and the root file `Main.lean` of project 15, which
  states the abc conjecture in its classical form and proves it from one of those 20 files. The lakefiles of
  these two projects list every file among the default targets. In their runs the build of the proof files was
  therefore followed by a plain `lake build`, which compiled the remaining files with no errors: 117 in project
  14 (6,525 modules in all) and 21 in project 15 (12,611 in all). Every Lean file of the two projects is
  compiled in the runs reported above. The per-target checks and the replays concern the proof files and what
  they import, as in the other projects;
* the 16 root files `Main.lean` and `Main2.lean` of projects 01–13, which consist of `import` lines for proof
  files of their project, all of them built.

Lean records no references for a file it does not build, and the builds from which the final names were applied
were builds of the proof files. In the unimported files the names were therefore applied from the text alone.
Compiling them found three lines that referred, through a namespace that the final renaming renamed, to a
declaration that itself lives in such a file; the namespace kept its earlier word there. They are in
`14-l-function-zeros/src/P/ArtinLFunctions/ArtinHolomorphy/ArtinLSeries.lean` (line 8),
`15-zilber-pink/src/P/FlatIntegralEstimates/SignTypeTables/TendstoFilterGt.lean` (line 16) and
`15-zilber-pink/src/P/GaloisGaussianGeometry/BaseGeometryExistence/FullCardIdentity.lean` (line 15). The
corrections are part of the recorded replacements that [`tools/check_final.py`](tools/check_final.py) applies, and
projects 14 and 15 were run again in full after them: those are the runs reported above.

## History

The release as received (12 December 2026) passed Lean's kernels, but some independent checkers stopped on some
targets without rejecting anything; the [edits](edits/EDITS.md) remove every such stop. The edited release
(still under its coded names) was then verified with the same checks, and then the readable edition (15 December), in its
first layout and with the dictionary's words. Building the readable edition for the first time showed two things,
both fixed before those runs: module names in `open private … from` lines had to follow the new layout, and two
proofs in one file depended on the order of constant names (the twelfth edit). All 448 checks and 50 replays of
the 15 December runs passed.

On 16 December the names were made final (step 4 of [How this edition was made](README.md#how-this-edition-was-made)):
2,193 names chosen individually, by reading each declaration or from the published statements, and reviewed
twice, with files and directories renamed to match.
Nothing but names, paths and the spacing that follows from them changed ([`tools/check_final.py`](tools/check_final.py)
reproduces every Lean file of this repository from the release, the edited files and the published tables), and
the whole verification was repeated on the final files: the results above. As a further check on the renaming, the
constants of each final build were matched with those of the build of the edited release: in every project each
constant corresponds to exactly one, of the same kind and in the same file at the same lines. The exceptions are
the edited files, where lines moved and one lemma was added, and three theorems of project 01 that two files both
state (Lean keeps one copy, and which one depends on the order of imports).

After these runs, 137 declarations and namespaces that had inherited a word from an unrelated declaration were
renamed (step 5 of [How this edition was made](README.md#how-this-edition-was-made), basis
`Inherited word replaced` in [`names/renames.tsv`](names/renames.tsv)). Only identifier spellings changed, in
1,627 files, and `tools/check_final.py` applies the new replacements, but this tree has not been built: the results
above are for the tree before that change.

Projects 14 and 15 were first run from the final files with three lines still uncorrected in files that no proof
file imports (see above); those runs, which built only what the proof files import, passed every check. Both
projects were then run again from the corrected files, with the additional `lake build` of every file, and the
results above are those of the second runs.
