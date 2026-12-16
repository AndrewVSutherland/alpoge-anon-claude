import P.NumberFieldAbc.HasseDerivatives.FibreSymbols
import P.AbcRelativeForms.TowerExponentBounds.MaxStep
import P.NumberFieldAbc.DenominatorBounds.ShortFilter
import P.NumberFieldAbc.RelativeForm.LevelsConclusion
import P.NumberFieldAbc.RelativeForm.Constants
import P.NumberFieldAbc.RelativeForm.ExistsEtaleChart
import P.NumberFieldAbc.RelativeForm.BGtLift
import P.NumberFieldAbc.RelativeForm.ArithmeticRelativeForm2
import P.NumberFieldAbc.RelativeForm.ValuationIdentityArch
import P.NumberFieldAbc.RelativeForm.FIdentityArithmetic
import P.NumberFieldAbc.RelativeForm.ArithmeticSubmoduleMatrix
import P.NumberFieldAbc.RelativeForm.MvPolynomialFactorial
import P.NumberFieldAbc.RelativeForm.Matrix
import P.NumberFieldAbc.RelativeForm.CutUniv
import P.NumberFieldAbc.RelativeForm.LeTransMulLeMulOfNonnegLeft
import P.NumberFieldAbc.UniformEffectiveAlgebra.PointLaurentSeries
import P.NumberFieldAbc.RelativeForm.TotalDegreeCard
import P.NumberFieldAbc.RelativeForm.EmptyElim

namespace Arithmetic.RelativeForm

theorem rootRelativeForm : (∀ r n, RelativeAt r n (arithmeticRelativeForm_2 r n) (arithmeticRelativeForm_3 r n)) ∧ RelativeAtTowerCondition :=
  relativeAt
    ⟨maxStep, shortFilter, hcalcCard_2, bGtCancel, hstepNumBound_2, ClsPrimesCondition.levelsConclusionScaleDenominator,
        bGtLift,
      arithmeticRelativeForm_4⟩
    ⟨valuationIdentityArch, arithmeticOne_4, bGtHc, hgateTotalDegree⟩
    ⟨hcongStepHunitOrder, lmulCharpolyPowerSeries, fIdentityArithmetic, algebraicClosureArithmetic, toAlgebraOfAlgebraMapEq, keyMaximalIdeal,
        subNeZeroFinitePlace,
      ClsPrimesCondition.finitePlaceRangeFilter, ClsPrimesCondition.linearPlace, mvPolynomialFactorial⟩
    ⟨basisCard, hstepPowerSeries, cutUniv, hstepHsize_2, inlInr_28, totalDegreeCard,
        lmulCharpoly_2, leTransMulLeMulOfNonnegLeft,
      hsizePowBound, dualContractionCoordinateCompare, bGtFactorial⟩

theorem relativeAt_tower : RelativeAtTowerCondition := rootRelativeForm.2

end Arithmetic.RelativeForm
