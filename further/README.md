# Standalone statements of the further theorems

The source proves theorems that are not among the 41 published statements; the top-level README lists them under
[Further theorems in the source](../README.md#further-theorems-in-the-source) and says what each one states. This
directory gives 60 of them the form that the published statements have: a statement over Mathlib alone, a
challenge, and a proof of the challenge from the source. The files here were written for this edition; they are not
the authors'.

* [`statements/`](statements/) (60 files). `X.lean` imports only Mathlib and defines `X.Statement : Prop`,
  the proposition that the source's theorem proves. The definitions it needs are copied from the source, under the
  names they have in this edition, and placed in the namespace `X`; their bodies are unchanged except that
  namespace qualifiers are dropped where the copy made them unnecessary. The comment at the top says in words what
  the statement is and names the theorem of the source. The files have between
  19 and 210 lines (4,326 in all). The explicit constants are kept as the source defines them,
  which is why some statements carry a block of small arithmetic definitions.
* [`challenges/`](challenges/). `XProved.lean` is the challenge: it imports the statement and states
  `theorem XProof.theoremProved : X.Statement := sorry`.
* [`bridges/`](bridges/). `XProved.lean` proves the challenge. It imports the statement and the module of the source
  that holds the theorem, proves each copied definition equal to the source's (by `rfl` or by unfolding both sides;
  where a structure had to be copied, through the evident field-by-field correspondence), and obtains
  `XProof.theoremProved` from the source's theorem. It contains no mathematics.
* [`theorems.tsv`](theorems.tsv). Columns `statement`, `theorem` (the theorem of the source), `project`, `file`,
  `statement_lines`, `explorer_view` (a view of the [explorer](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/) that contains the theorem; empty
  for the one in a file that no proof file imports), `description` (what the theorem says, as in the top-level
  README).

To check one, copy its statement and bridge into the project's `src/Statements/` and build the bridge:

```sh
cd projects/07-polynomial-values
cp ../../further/statements/FreyMazurRationals.lean ../../further/bridges/FreyMazurRationalsProved.lean src/Statements/
lake build +Statements.FreyMazurRationalsProved
```

[`VERIFICATION.md`](../VERIFICATION.md#the-further-theorems) says what was checked.

[`formal-conjectures/`](formal-conjectures/) has bridges from some of these statements to statements of Formal
Conjectures.

Two of the further theorems have no file here: the conditional forms of the two theorems on Artin L-functions
(`ArtinLSeries.ArithmeticCondition_6.regularizedArtinGRH` and `…regularizedArtinHolomorphy`), whose hypotheses need
about 1,500 lines of definitions. The unconditional forms are here
(`ArtinGeneralizedRiemannHypothesis`, `ArtinRegularizedHolomorphy`).

| Statement | Theorem in the source | Project | Lines |
| --- | --- | --- | --- |
| [`AbelianVarietyEndomorphismRings`](statements/AbelianVarietyEndomorphismRings.lean) | [`TorsionPoints.uniformEndRings`](../projects/01-torsion-lang-silverman-shafarevich/src/P/EffectiveAbelianVarieties/UniformTorsionBounds/TorsionConjecture.lean) | 01 | 93 |
| [`AbelianVarietyPeriodData`](statements/AbelianVarietyPeriodData.lean) | [`TorsionPoints.uniformPeriodData`](../projects/01-torsion-lang-silverman-shafarevich/src/P/EffectiveAbelianVarieties/UniformTorsionBounds/TorsionConjecture.lean) | 01 | 100 |
| [`DynamicalHeightGap`](statements/DynamicalHeightGap.lean) | [`SmallPointsDescent.heightGap`](../projects/01-torsion-lang-silverman-shafarevich/src/P/ArithmeticDynamics/UniformPreperiodicity/ProjectiveSpace.lean) | 01 | 40 |
| [`EllipticTorsionPolynomialBound`](statements/EllipticTorsionPolynomialBound.lean) | [`ProjectiveLineBounds.ellipticTorsionPolyBound`](../projects/01-torsion-lang-silverman-shafarevich/src/P/ArithmeticDynamics/UniformPreperiodicity/ProjectiveLine.lean) | 01 | 22 |
| [`HeightGapFromSmallPoints`](statements/HeightGapFromSmallPoints.lean) | [`SmallPointsDescent.Z.heightGap`](../projects/01-torsion-lang-silverman-shafarevich/src/P/TranscendenceValuations/AckermannDegreeBounds/AckMonoRightAck.lean) | 01 | 44 |
| [`HeightGapProjectiveLine`](statements/HeightGapProjectiveLine.lean) | [`ProjectiveLineBounds.heightGapPolyBound`](../projects/01-torsion-lang-silverman-shafarevich/src/P/ArithmeticDynamics/UniformPreperiodicity/ProjectiveLine.lean) | 01 | 83 |
| [`PreperiodicFromSmallPoints`](statements/PreperiodicFromSmallPoints.lean) | [`SmallPointsDescent.Z.uniform`](../projects/01-torsion-lang-silverman-shafarevich/src/P/TranscendenceValuations/AckermannDegreeBounds/AckMonoRightAck.lean) | 01 | 44 |
| [`PreperiodicPointsProjectiveLine`](statements/PreperiodicPointsProjectiveLine.lean) | [`ProjectiveLineBounds.preperiodicPolyBound`](../projects/01-torsion-lang-silverman-shafarevich/src/P/ArithmeticDynamics/UniformPreperiodicity/ProjectiveLine.lean) | 01 | 50 |
| [`RamanujanSystemTranscendence`](statements/RamanujanSystemTranscendence.lean) | [`UnlikelyIntersections.ArithmeticCondition_6.ramanujanTrdegSum`](../projects/01-torsion-lang-silverman-shafarevich/src/P/EllipticTranscendence/UnlikelyIntersections/RamanujanTrdegSum.lean) | 01 | 37 |
| [`ResolutionOfSingularities`](statements/ResolutionOfSingularities.lean) | [`FunctorialResolution.strongResolutionOfSingularitiesCharZero`](../projects/01-torsion-lang-silverman-shafarevich/src/R/BlowupsOfSchemes/EmbeddedResolution/HironakaTheorem.lean) | 01 | 180 |
| [`SmallPointsProjectiveLine`](statements/SmallPointsProjectiveLine.lean) | [`ProjectiveLineBounds.smallPointsPolyBound`](../projects/01-torsion-lang-silverman-shafarevich/src/P/ArithmeticDynamics/UniformPreperiodicity/ProjectiveLine.lean) | 01 | 80 |
| [`UniformPreperiodicPoints`](statements/UniformPreperiodicPoints.lean) | [`SmallPointsDescent.uniform`](../projects/01-torsion-lang-silverman-shafarevich/src/P/ArithmeticDynamics/UniformPreperiodicity/ProjectiveSpace.lean) | 01 | 37 |
| [`UniformSmallPoints`](statements/UniformSmallPoints.lean) | [`SmallPointsDescent.small`](../projects/01-torsion-lang-silverman-shafarevich/src/P/ArithmeticDynamics/UniformPreperiodicity/ProjectiveSpace.lean) | 01 | 39 |
| [`IntegralPointsNumberFields`](statements/IntegralPointsNumberFields.lean) | [`Arithmetic.CurveAndDistanceBounds.nfIntegralPoints_card_le`](../projects/03-effective-mordell-skolem-ridout/src/P/DiophantineApplications/CurveAndDistanceBounds/UniformBounds.lean) | 03 | 50 |
| [`RationalDistanceSetsGeneralPosition`](statements/RationalDistanceSetsGeneralPosition.lean) | [`Arithmetic.CurveAndDistanceBounds.rationalDistance_generalPosition`](../projects/03-effective-mordell-skolem-ridout/src/P/DiophantineApplications/CurveAndDistanceBounds/UniformBounds.lean) | 03 | 37 |
| [`RationalDistanceSetsLineOrCircle`](statements/RationalDistanceSetsLineOrCircle.lean) | [`Arithmetic.CurveAndDistanceBounds.rationalDistance_lineOrCircle`](../projects/03-effective-mordell-skolem-ridout/src/P/DiophantineApplications/CurveAndDistanceBounds/UniformBounds.lean) | 03 | 33 |
| [`RationalDistanceSetsNearLineOrCircle`](statements/RationalDistanceSetsNearLineOrCircle.lean) | [`Arithmetic.CurveAndDistanceBounds.rationalDistance_nearLineOrCircle`](../projects/03-effective-mordell-skolem-ridout/src/P/DiophantineApplications/CurveAndDistanceBounds/UniformBounds.lean) | 03 | 36 |
| [`AnchoredRationalDistance`](statements/AnchoredRationalDistance.lean) | [`Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.anchoredRationalDistance`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ConsecutiveSquareValues/SquareValuesAndRationalDistances.lean) | 05 | 188 |
| [`AnchoredRationalDistanceHeight`](statements/AnchoredRationalDistanceHeight.lean) | [`Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.anchoredLineCircleExceptionHeight`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ConsecutiveSquareValues/SquareValuesAndRationalDistances.lean) | 05 | 170 |
| [`AsymptoticFermat`](statements/AsymptoticFermat.lean) | [`Arithmetic.AckermannBounds.NatCastFloorEqFloorLeFloorTheory.asymptoticFermat`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ExplicitConsequences/MultiplesSquaresAndPowers.lean) | 05 | 51 |
| [`AsymptoticFermatCoefficients`](statements/AsymptoticFermatCoefficients.lean) | [`Arithmetic.AckermannBounds.NatCastFloorEqFloorLeFloorTheory.asymptoticFermat_coeff`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ExplicitConsequences/MultiplesSquaresAndPowers.lean) | 05 | 63 |
| [`BuchiMultiplicationDefinable`](statements/BuchiMultiplicationDefinable.lean) | [`Arithmetic.AckermannBounds.NatCastFloorEqFloorLeFloorTheory.mul_buchiDefinable`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ExplicitConsequences/MultiplesSquaresAndPowers.lean) | 05 | 106 |
| [`BuchiProblem`](statements/BuchiProblem.lean) | [`Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.buchi_integerSquares`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ConsecutiveSquareValues/SquareValuesAndRationalDistances.lean) | 05 | 103 |
| [`BuchiSquaringDefinable`](statements/BuchiSquaringDefinable.lean) | [`Arithmetic.AckermannBounds.NatCastFloorEqFloorLeFloorTheory.squaring_buchiDefinable`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ExplicitConsequences/MultiplesSquaresAndPowers.lean) | 05 | 105 |
| [`CubicSquareProgressions`](statements/CubicSquareProgressions.lean) | [`Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.separableCubic_noSquareProgression`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ConsecutiveSquareValues/SquareValuesAndRationalDistances.lean) | 05 | 102 |
| [`EllipticPrimitiveDivisors`](statements/EllipticPrimitiveDivisors.lean) | [`Arithmetic.AckermannBounds.NatCastFloorEqFloorLeFloorTheory.exists_ellipticPrimitiveDivisor`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ExplicitConsequences/MultiplesSquaresAndPowers.lean) | 05 | 107 |
| [`ExplicitAbcConsequences`](statements/ExplicitAbcConsequences.lean) | [`Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.explicitAbcConsequences`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/AbcPolynomialMethod/TowerConstants/AbcStatementTower.lean) | 05 | 164 |
| [`GoormaghtighEquation`](statements/GoormaghtighEquation.lean) | [`Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.goormaghtigh_bounded`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/PolynomialValueRadicals/ExplicitConstantsFormLamIdentity.lean) | 05 | 63 |
| [`IntegralMultiples`](statements/IntegralMultiples.lean) | [`Arithmetic.AckermannBounds.NatCastFloorEqFloorLeFloorTheory.integralMultiples_natAbs_le`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ExplicitConsequences/MultiplesSquaresAndPowers.lean) | 05 | 117 |
| [`MonicPowerValues`](statements/MonicPowerValues.lean) | [`Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.eq_X_add_C_pow_of_rthPowerValues`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ConsecutiveSquareValues/SquareValuesAndRationalDistances.lean) | 05 | 102 |
| [`PerfectPowerProgressions`](statements/PerfectPowerProgressions.lean) | [`Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.perfectPowerProgression_bounded`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/PolynomialValueRadicals/ExplicitConstantsFormLamIdentity.lean) | 05 | 57 |
| [`PowerFreeValuesBoxes`](statements/PowerFreeValuesBoxes.lean) | [`Arithmetic.AckermannBounds.PowerFreeBoxes.powerFreeValues_boxDensity`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/PowerFreeValueDensities/ShortBoxDensity.lean) | 05 | 210 |
| [`PowerFreeValuesDyadic`](statements/PowerFreeValuesDyadic.lean) | [`Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.exists_powerFreeValue_Ioc_two_mul`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/PolynomialValueRadicals/ExplicitConstantsFormLamIdentity.lean) | 05 | 74 |
| [`PowerFreeValuesPowerSaving`](statements/PowerFreeValuesPowerSaving.lean) | [`Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.powerFreeValues_powerSaving`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/PowerFreeValueDensities/IntegerAndPrimeArguments.lean) | 05 | 73 |
| [`PowerFreeValuesShortIntervals`](statements/PowerFreeValuesShortIntervals.lean) | [`Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.powerFreeValues_shortIntervals`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/PolynomialValueRadicals/ExplicitConstantsFormLamIdentity.lean) | 05 | 81 |
| [`PowerfulValues`](statements/PowerfulValues.lean) | [`Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.monicSeparable_not_allPowerfulValues`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ConsecutiveSquareValues/SquareValuesAndRationalDistances.lean) | 05 | 104 |
| [`SIntegralMultiples`](statements/SIntegralMultiples.lean) | [`Arithmetic.AckermannBounds.NatCastFloorEqFloorLeFloorTheory.sIntegralMultiples_sq_le`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ExplicitConsequences/MultiplesSquaresAndPowers.lean) | 05 | 124 |
| [`SeparableSquareValues`](statements/SeparableSquareValues.lean) | [`Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.separable_not_allSquareValues`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ConsecutiveSquareValues/SquareValuesAndRationalDistances.lean) | 05 | 102 |
| [`SquareValues`](statements/SquareValues.lean) | [`Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.isSquare_of_squareValues`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/ConsecutiveSquareValues/SquareValuesAndRationalDistances.lean) | 05 | 102 |
| [`SquarefreeInShortIntervals`](statements/SquarefreeInShortIntervals.lean) | [`Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.exists_squarefree_shortInterval`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/PolynomialValueRadicals/ExplicitConstantsFormLamIdentity.lean) | 05 | 67 |
| [`SquarefreeShortIntervals`](statements/SquarefreeShortIntervals.lean) | [`Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.squarefree_shortIntervals`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/PolynomialValueRadicals/ExplicitConstantsFormLamIdentity.lean) | 05 | 69 |
| [`SquarefreeValuesAtPrimes`](statements/SquarefreeValuesAtPrimes.lean) | [`Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.infinite_prime_squarefree_eval`](../projects/05-szpiro-fueter-polya-faltings-cosets/src/P/DiophantineApplications/PowerFreeValueDensities/IntegerAndPrimeArguments.lean) | 05 | 25 |
| [`FreyMazurNumberFields`](statements/FreyMazurNumberFields.lean) | [`freyMazurOverNumberFields`](../projects/07-polynomial-values/src/P/EllipticGaloisImages/SerreUniformityAndFreyMazur/NumberFieldTheorem.lean) | 07 | 35 |
| [`FreyMazurRationals`](statements/FreyMazurRationals.lean) | [`freyMazurRatAbove`](../projects/07-polynomial-values/src/P/EllipticGaloisImages/SerreUniformityAndFreyMazur/RationalTheorems.lean) | 07 | 30 |
| [`IntegralPointsCount`](statements/IntegralPointsCount.lean) | [`Arithmetic.ComputableAckLeAckTheory.integralPoints_card_le`](../projects/07-polynomial-values/src/P/DiophantineApplications/CurveFunctionFields/JumpBaseBound.lean) | 07 | 21 |
| [`SIntegralPointsCount`](statements/SIntegralPointsCount.lean) | [`Arithmetic.ComputableAckLeAckTheory.sIntegralPoints_card_le`](../projects/07-polynomial-values/src/P/DiophantineApplications/CurveFunctionFields/JumpBaseBound.lean) | 07 | 29 |
| [`SerreUniformityAndFreyMazur`](statements/SerreUniformityAndFreyMazur.lean) | [`Arithmetic.SubTranscendentalCondition.ToBlocksCondition.serreAndFreyMazurRatAbove`](../projects/07-polynomial-values/src/P/EllipticGaloisImages/SerreUniformityAndFreyMazur/RationalTheorems.lean) | 07 | 51 |
| [`RationalDistanceSetsGeneralPositionVariant`](statements/RationalDistanceSetsGeneralPositionVariant.lean) | [`Arithmetic.CurveBounds.rationalDistance_generalPosition`](../projects/08-uniform-mordell-count/src/P/DiophantineApplications/CurveDerivativeSizes/DegreeBound.lean) | 08 | 52 |
| [`RationalDistanceSetsLineOrCircleVariant`](statements/RationalDistanceSetsLineOrCircleVariant.lean) | [`Arithmetic.CurveBounds.rationalDistance_lineOrCircle`](../projects/08-uniform-mordell-count/src/P/DiophantineApplications/CurveDerivativeSizes/DegreeBound.lean) | 08 | 48 |
| [`RationalDistanceSetsNearLineOrCircleVariant`](statements/RationalDistanceSetsNearLineOrCircleVariant.lean) | [`Arithmetic.CurveBounds.rationalDistance_nearLineOrCircle`](../projects/08-uniform-mordell-count/src/P/DiophantineApplications/CurveDerivativeSizes/DegreeBound.lean) | 08 | 51 |
| [`ManyTermAbc`](statements/ManyTermAbc.lean) | [`ExplicitBounds.SubspaceTheorem.manyTermAbc_computable`](../projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/SubspaceTheoremEstimates/CCComputable.lean) | 11 | 52 |
| [`FourTermMixedExponents`](statements/FourTermMixedExponents.lean) | [`Arithmetic.SubIffFamCondition.fourTermMixedExponents_natAbs_le`](../projects/12-four-term-equation/src/P/DiophantineApplications/PlaneOcticHeights/MixedExponentBounds.lean) | 12 | 29 |
| [`LowGenusFermatCurves`](statements/LowGenusFermatCurves.lean) | [`Arithmetic.PlaneOctic.lowGenusFermatCurves_classification`](../projects/12-four-term-equation/src/P/DiophantineApplications/PlaneOcticHeights/FourTermBoundsAndFermatCurves.lean) | 12 | 78 |
| [`OcticEqualSums`](statements/OcticEqualSums.lean) | [`Arithmetic.PlaneOctic.octicEqualSums_finite`](../projects/12-four-term-equation/src/P/DiophantineApplications/PlaneOcticHeights/FourTermBoundsAndFermatCurves.lean) | 12 | 27 |
| [`PlaneOcticGeometry`](statements/PlaneOcticGeometry.lean) | [`Arithmetic.PlaneOctic.planeOctic_geometry`](../projects/12-four-term-equation/src/P/DiophantineApplications/PlaneOcticHeights/FourTermBoundsAndFermatCurves.lean) | 12 | 51 |
| [`SevenFullHeights`](statements/SevenFullHeights.lean) | [`Arithmetic.PlaneOctic.sevenFull_isOnOctic_or_logHeight_le`](../projects/12-four-term-equation/src/P/DiophantineApplications/PlaneOcticHeights/FourTermBoundsAndFermatCurves.lean) | 12 | 62 |
| [`SevenFullSums`](statements/SevenFullSums.lean) | [`Arithmetic.PlaneOctic.sevenFullSums_infinite_iff`](../projects/12-four-term-equation/src/P/DiophantineApplications/PlaneOcticHeights/FourTermBoundsAndFermatCurves.lean) | 12 | 46 |
| [`ArtinGeneralizedRiemannHypothesis`](statements/ArtinGeneralizedRiemannHypothesis.lean) | [`ArtinLSeries.Unconditional.regularizedArtinGRH`](../projects/14-l-function-zeros/src/P/ArtinLFunctions/ArtinHolomorphy/RegularizedArtinHolomorphy.lean) | 14 | 58 |
| [`ArtinRegularizedHolomorphy`](statements/ArtinRegularizedHolomorphy.lean) | [`ArtinLSeries.Unconditional.regularizedArtinHolomorphy`](../projects/14-l-function-zeros/src/P/ArtinLFunctions/ArtinHolomorphy/RegularizedArtinHolomorphy.lean) | 14 | 53 |
| [`AbcConjecture`](statements/AbcConjecture.lean) | [`coprimeLeRadical`](../projects/15-zilber-pink/src/Main.lean) | 15 | 19 |
