import P.NumberFieldHouses.GaussianGeometryEstimates.SubStepCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SumLeTsumHTheory

theorem valueNonneg_120 (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (h : Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.relGrpOver_2 ℓ S T) : 0 ≤ A.B.boundConditionPrimesLog q S T := by
  have h' : Real.log q * A.B.relGrpOver_2 q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.relGrpOver_2 ℓ S T := by
    have h'' := h.sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rwa [Finset.sum_singleton] at h''
  unfold NumberFieldPrimesPlaceDegData.boundConditionPrimesLog NumberFieldPrimesPlaceDegData.withZeroMultiplicative
  linarith

end SumLeTsumHTheory

theorem valueNonnegSummable (deg : SummableNeTopOfTsumNeTopTheory.SubCondition_5) (summable : SummableNeTopOfTsumNeTopTheory.SubSummableCondition)
    (hInProof_4 : SummableNeTopOfTsumNeTopTheory.PrimesSubCondition_7) : PrimesSubCondition_3 := by
  intro A q n S T hS hT
  refine ⟨SumLeTsumHTheory.valueNonneg_120 A q (summable A S T hS hT), ?_⟩
  have hdegImpl := deg A S T hS hT
  have hb := mul_le_mul_of_nonneg_left (hInProof_4 A q S T n hS hT) (Real.log_natCast_nonneg (q : ℕ))
  unfold SubmoduleMaskElimMaskData.polynomialInProof_2 NumberFieldPrimesPlaceDegData.boundConditionPrimesLog
  linarith [hb, hdegImpl]

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates
