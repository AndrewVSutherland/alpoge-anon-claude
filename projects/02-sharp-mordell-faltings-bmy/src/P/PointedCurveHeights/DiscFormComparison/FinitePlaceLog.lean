import P.PointedCurveHeights.DiscFormComparison.BaseChange

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.DiscFormComparison

private theorem arithmeticInProof_323 {F : Type} [Field F] [NumberField F] {m : ℕ} {A : Subalgebra F F⸨X⸩} {h h' : ℝ}
    (hh : FormsLe m A h) (hle : h ≤ h') : FormsLe m A h' :=
  fun η θ hη hθ hfin => (hh η θ hη hθ hfin).trans hle

theorem finitePlaceLog_7 : BaseChangeCondition_2 := by
  intro baseInProof_25 hRootInProof_4 g r ε B hg typCondition_2 F E _ _ _ _ _ hr A S hA hS m hm
  obtain ⟨hHr_3, carrierInProof_15⟩ := baseInProof_25 F E g A
    ((1 + ε) * (primeSum (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B) ⟨hA.2.1, hA.2.2⟩
  refine arithmeticInProof_323 (hRootInProof_4 E g m (extend A E) _ hg hm hHr_3 (carrierInProof_15 (typCondition_2 F hr A S hA hS))) ?_
  have hr' : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have htower : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h0 : 0 ≤ (m : ℝ) * finrank F E := by positivity
  rw [htower]
  nlinarith [mul_le_mul_of_nonneg_left hr' h0]

end Arithmetic.MilnorWood.DiscFormComparison
