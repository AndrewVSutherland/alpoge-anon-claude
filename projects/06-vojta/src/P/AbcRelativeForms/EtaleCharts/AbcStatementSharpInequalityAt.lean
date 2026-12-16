import P.ArithmeticVariants.SharpInequalityAssembly.IntegerSimpleRootIffGateData2
import P.AbcRelativeForms.EtaleCharts.FinrankBoundPowLePowRight
import P.AbcRelativeForms.EtaleCharts.ExpSymConstantZero
import P.AbcRelativeForms.MinimalPolynomialModels.MvPolynomialSmallAevalIsLeftDataMono
import P.AbcRelativeForms.EtaleCharts.HyPowerSeries
import P.AbcRelativeForms.EtaleCharts.MatrixAdjoinRoot
import P.AbcRelativeForms.EtaleCharts.Order
import P.AbcRelativeForms.EtaleCharts.InlInrHeight
import P.AbcRelativeForms.EtaleCharts.PowerSeriesScale
import P.AbcRelativeForms.EtaleCharts.TotalDegreeCard
import P.AbcRelativeForms.EtaleCharts.OneLeTwoPowLtTwoPowSelf
import P.AbcRelativeForms.EtaleCharts.SupportMatrix

namespace Arithmetic.Variants.Toolkit.MvPolynomialReflMoveIntegerCases
open Arithmetic.One Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.WittVectorMethod.NumberFieldSide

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

theorem abcStatementSharpInequalityAt_2 (bGt : MonotoneConditionCondition) (gate : ∀ a, NumberFieldCardCondition a (existsLogCard a 8)) (symbols : MvPolynomialEffectiveFormCondition)
    (algebraicIndependentGtIdeal : ArithmeticSubmoduleMatrixCondition_2 PrimeCharPCondition.arithmeticSubmoduleMatrix_3) (zero : NumberFieldFinrankCondition_28 arithmeticSubmoduleMatrix_4) :
    (∀ d n : ℕ, AbcStatement.SharpInequalityAt d (1 / (n + 1)) (abcStatementSharpInequalityAll d n)) ∧ AbcStatement.SharpInequalityAtTowerCondition :=
  computableCurves integerSimple bGt gate symbols algebraicIndependentGtIdeal zero monoInProof_8

end Arithmetic.Variants.Toolkit.MvPolynomialReflMoveIntegerCases
