import P.PointedCurveHeights.DiscFormComparison.AvoidsCenters2

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.ValuationSubringSubfieldDerivation

private theorem arithmeticGeneratorsCondition_3 {F : Type} [Field F] [NumberField F] {n m : ℕ} {A : Subalgebra F F⸨X⸩}
    {χ : Fin n → A →ₐ[F] F} {h h' : ℝ} (hh : PolarFormsLe m χ h) (hle : h ≤ h') : PolarFormsLe m χ h' :=
  fun η θ hη hθ hfin => (hh η θ hη hθ hfin).trans hle

theorem hrInProof : ArithmeticGeneratorsCondition_6 := by
  intro baseInProof_25 formHeightInProof_15 g n r ε B hg typCondition_2 F E _ _ _ _ _ hr A χ S hA hχ hS
  obtain ⟨hHr_3, χ', hValuationIff, carrierInProof_15⟩ := baseInProof_25 F E g n A χ ⟨hA.2.1, hA.2.2⟩
  refine ⟨χ', hValuationIff, fun m hm => ?_⟩
  refine arithmeticGeneratorsCondition_3 (formHeightInProof_15 E g n m (extend A E) χ' _ hg hm hHr_3 (carrierInProof_15 _ (typCondition_2 F hr A χ S hA hχ hS))) ?_
  have hr' : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have htower : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h0 : 0 ≤ (m : ℝ) * finrank F E := by positivity
  rw [htower]
  nlinarith [mul_le_mul_of_nonneg_left hr' h0]

end Arithmetic.MilnorWood.MarkedCurves.ValuationSubringSubfieldDerivation
