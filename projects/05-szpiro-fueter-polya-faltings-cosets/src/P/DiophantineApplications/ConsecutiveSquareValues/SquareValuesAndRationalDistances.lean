import P.DiophantineApplications.PolynomialValueRadicals.ExplicitConstantsFormLamIdentity
import P.DiophantineApplications.EffectiveNumberFieldBounds.ComputableJump

namespace Arithmetic.AckermannBounds.SquareValuesAndRationalDistances

open Corollaries Corollaries.EffectiveNumberFieldBounds NumberField Module OfNatLeAbsPosTheory

def arithmeticInProof_91 : ℕ → ℕ → ℕ → ℕ → ℕ := corollariesInProof_48 corollariesInProof_24 corollariesInProof_27 ExplicitConstantsForm.lamIdentity_11

def polyValueAbcConstant : ℕ → ℕ → ℕ → ℕ → ℕ := corollariesInProof_76 corollariesInProof_24 corollariesInProof_27 ExplicitConstantsForm.sharpConstant

def arithmeticInProof_331 (e H d n : ℕ) : ℕ := arithmeticInProof_91 e H d n + arithmeticInProof_131 e H n

theorem jumpArithmetic_4 : NumberFieldCondition_27 (jumpInProof_5 arithmeticInProof_91) :=
  jumpInProof_18 aevalNeIdeal

theorem finrankSelfNumberFieldDiscrGt :
    PolynomialNatDegreeCondition_5 (jumpInProof_5 fun e H _ n => explicitConstantsFormLamIdentity 1 1 e H n) :=
  jumpGt_5 (by simpa only [finrank_self, Rat.numberField_discr, Int.natAbs_one] using finrankDiscr ℚ)

theorem buchi_integerSquares : BuchiBound (valueRunBound polyValueAbcConstant 2) :=
  corollariesInProof_234 separableCondition

theorem monicSeparable_not_allPowerfulValues : MonicPowerfulValuesBound (valueRunBound polyValueAbcConstant) :=
  corollariesInProof_280 separableCondition

theorem eq_X_add_C_pow_of_rthPowerValues : MonicPowerValuesBound (valueRunBound polyValueAbcConstant) :=
  corollariesInProof_321 separableCondition

theorem separable_not_allSquareValues : SeparableSquareValuesBound (valueRunBound polyValueAbcConstant) :=
  corollariesInProof_298 separableCondition

theorem separableCubic_noSquareProgression : CubicSquareProgressionBound (valueRunBound polyValueAbcConstant 3) :=
  corollariesInProof_310 separableCondition

theorem rangeGt_14 :
    EuclideanSpaceDistConditionCondition_2 (rangeInProof_9 fun e H _ n => arithmeticInProof_131 e H n) ∧
      EuclideanSpaceDistConditionCondition (rangeInProof_9 fun e H _ n => arithmeticInProof_131 e H n) :=
  rangeGt_8 mulNeZeroIdeal

theorem rangeInProof_96 : EuclideanSpaceCondition (rangeInProof_9 arithmeticInProof_91) :=
  rangeInProof_68 aevalNeIdeal

theorem anchoredRationalDistance :
    AnchoredLineCircleOrHeight (rangeInProof_9 arithmeticInProof_331) ∧ AnchoredLineCircleOrCard (rangeInProof_9 arithmeticInProof_331) ∧
      AnchoredOnAlgebraicCurve (rangeInProof_9 arithmeticInProof_331) ∧ AnchoredPorous (rangeInProof_9 arithmeticInProof_331) :=
  rangeGt_7 aevalNeIdeal mulNeZeroIdeal

theorem isSquare_of_squareValues : SquareValuesBound fun r => (r + 1) * (valueRunBound polyValueAbcConstant r + 1) :=
  addGt_97 separableCondition

theorem anchoredLineCircleExceptionHeight : AnchoredLineCircleExceptionHeight (rangeInProof_9 arithmeticInProof_331) :=
  rangeGtAdd_2 aevalNeIdeal mulNeZeroIdeal

end Arithmetic.AckermannBounds.SquareValuesAndRationalDistances
