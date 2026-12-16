import P.AbcRelativeForms.TaylorHenselLifting.FibreSymbols
import P.AbcRelativeForms.TowerExponentBounds.MaxStep
import P.EffectiveVojtaInequality.FunctionFieldDerivations.ShortFilter
import P.AbcRelativeForms.TowerExponentBounds.HcalcCard
import P.AbcRelativeForms.TowerExponentBounds.Constants
import P.AbcRelativeForms.TowerExponentBounds.HstepNumBound
import P.AbcRelativeForms.FinitePlaceNorms.LinearPlace
import P.AbcRelativeForms.TowerExponentBounds.BGtLift
import P.AbcRelativeForms.TowerExponentBounds.ArithmeticRelativeForm
import P.AbcRelativeForms.TowerExponentBounds.ValuationIdentityArch
import P.ArithmeticVariants.ChartSizes.ArithmeticOne
import P.AbcRelativeForms.EtaleCharts.BGtHc2
import P.AbcRelativeForms.EtaleCharts.HgateTotalDegree
import P.AbcRelativeForms.TaylorHenselLifting.HcongStepHunitOrder
import P.AbcRelativeForms.TowerExponentBounds.LmulCharpolyPowerSeries
import P.AbcRelativeForms.TowerExponentBounds.FIdentityArithmetic
import P.AbcRelativeForms.TowerExponentBounds.PowerSeriesDualNumber2
import P.AbcRelativeForms.TowerExponentBounds.ArithmeticSubmoduleMatrix
import P.AbcRelativeForms.TowerExponentBounds.KeyMaximalIdeal
import P.AbcRelativeForms.TowerExponentBounds.SubNeZeroFinitePlace
import P.AbcRelativeForms.TowerExponentBounds.MvPolynomialFactorial
import P.AbcRelativeForms.TowerExponentBounds.Matrix
import P.AbcRelativeForms.TowerExponentBounds.HstepPowerSeries
import P.AbcRelativeForms.TowerExponentBounds.CutUniv
import P.AbcRelativeForms.TowerExponentBounds.HstepHsize
import P.ArithmeticVariants.UniformEffectiveAlgebra.PointLaurentSeries
import P.AbcRelativeForms.TowerExponentBounds.TotalDegreeCard
import P.AbcRelativeForms.TowerExponentBounds.LmulCharpoly
import P.AbcRelativeForms.TowerExponentBounds.LeTransMulLeMulOfNonnegLeft
import P.AbcRelativeForms.TowerExponentBounds.HsizePowBound
import P.AbcRelativeForms.TowerExponentBounds.EmptyElim
import P.AbcRelativeForms.TowerExponentBounds.BGtFactorial

namespace Arithmetic.RelativeForm

theorem rootRelativeForm : (∀ r n, RelativeAt r n (arithmeticRelativeForm_2 r n) (arithmeticRelativeForm_3 r n)) ∧ RelativeAtTowerCondition :=
  relativeAt
    ⟨maxStep, shortFilter, hcalcCard_2, bGtCancel, hstepNumBound_2, ClsPrimesCondition.levelsConclusionScaleDenominator, bGtLift,
      arithmeticRelativeForm_4⟩
    ⟨valuationIdentityArch, arithmeticOne_4, bGtHc, hgateTotalDegree⟩
    ⟨hcongStepHunitOrder, lmulCharpolyPowerSeries, fIdentityArithmetic, algebraicClosureArithmetic, toAlgebraOfAlgebraMapEq, keyMaximalIdeal, subNeZeroFinitePlace,
      ClsPrimesCondition.finitePlaceRangeFilter, ClsPrimesCondition.linearPlace, mvPolynomialFactorial⟩
    ⟨basisCard, hstepPowerSeries, cutUniv, hstepHsize_2, inlInr_28, totalDegreeCard, lmulCharpoly_2, leTransMulLeMulOfNonnegLeft,
      hsizePowBound, dualContractionCoordinateCompare, bGtFactorial⟩

theorem relativeAt_tower : RelativeAtTowerCondition := rootRelativeForm.2

end Arithmetic.RelativeForm
