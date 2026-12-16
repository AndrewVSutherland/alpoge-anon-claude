import P.AbcPolynomialMethod.FinalStage.IntegerSimpleRootIffGateData
import P.AbcPolynomialMethod.FinalStage.FinrankBoundPowLePowRight
import P.AbcPolynomialMethod.FinalStage.ExpSymConstantZero
import P.AbcPolynomialMethod.FinalStage.HyPowerSeries
import P.AbcPolynomialMethod.FinalStage.MatrixAdjoinRoot
import P.AbcPolynomialMethod.FinalStage.Order
import P.AbcPolynomialMethod.FinalStage.InlInrHeight
import P.AbcPolynomialMethod.FinalStage.PowerSeriesScale
import P.AbcPolynomialMethod.FinalStage.TotalDegreeCard
import P.AbcPolynomialMethod.FinalStage.OneLeTwoPowLtTwoPowSelf
import P.AbcPolynomialMethod.FinalStage.SupportMatrix

namespace ExplicitBounds.NumberFieldAbc.MvPolynomialReflMoveIntegerCases
open NumberFieldAbc.FinalStage NumberFieldAbc.GrowthSteps

theorem integerSimple : IntegerSimpleRootIffGateData where
  integer := expSymConstantZero
  submoduleLeSum := hgateTotalDegree
  simple := leAddRightLeSelfPow
  rootIff := hyPowerSeries
  relation := charpolyMatrix
  height := inlInrHeight
  mono := leTransMulLeMulOfNonnegLeft
  iooNeHasDerivAt := inlInr_28
  matrixCard := totalDegreeCard
  step := subInProof_40
  algebraicIndependentGtIdeal := dualContractionCoordinateCompare
  bound := finrankBoundPowLePowRight

theorem abcStatementSharpInequalityAt_2 (bGt : MonotoneConditionCondition) (gate : ∀ a, NumberFieldCardCondition a (existsLogCard a 8))
    (symbols : MvPolynomialEffectiveFormCondition)
    (algebraicIndependentGtIdeal : SharpInequalityReduction.ArithmeticSubmoduleMatrixCondition_2 SharpInequalityReduction.ArithmeticSubmoduleMatrixCondition_2.arithmeticSubmoduleMatrix_3) (zero :
        SharpInequalityReduction.NumberFieldFinrankCondition_28 SharpInequalityReduction.arithmeticSubmoduleMatrix_4) :
    (∀ d n : ℕ, AbcStatement.SharpInequalityAt d (1 / (n + 1)) (FinalStage.abcStatementSharpInequalityAll d n)) ∧ AbcStatement.SharpInequalityAtTowerCondition :=
  computableCurves integerSimple bGt gate symbols algebraicIndependentGtIdeal zero SharpInequalityReduction.monoInProof_8

end ExplicitBounds.NumberFieldAbc.MvPolynomialReflMoveIntegerCases
