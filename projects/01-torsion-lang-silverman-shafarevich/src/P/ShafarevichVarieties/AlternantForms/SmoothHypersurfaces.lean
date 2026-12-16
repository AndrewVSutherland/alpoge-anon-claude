import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.AlternantForms.MvPolynomialEqAeval

set_option autoImplicit false

open TensorProduct

namespace ProjectiveVarieties

theorem smoothHypersurfaces_41 : SmoothHypersurfaces.PairSpaceCondition → FiniteTypeDerivationCondition_3 := by
  intro hF p k A _ _ _ _ _ δ φ v
  obtain ⟨t, ht⟩ := coefficientNormImpl.rangeEqTop k A
  obtain ⟨c, B, hB, h⟩ := hF ℂ (ℂ ⊗[k] A) t (fun z => (z : ℂ ⊗[k] A)) (∑ i, v i • coefficientNormImpl.toAffinePoint (δ i))
    (by convert ht using 2; ext z; simp)
  set R : ℝ := 1 + ∑ i : t, ‖coefficientNormImpl.mvPolynomialEqAeval φ (i : ℂ ⊗[k] A)‖ with hSubmoduleConditionEqMaxSubmodule
  have hs0 : 0 ≤ ∑ i : t, ‖coefficientNormImpl.mvPolynomialEqAeval φ (i : ℂ ⊗[k] A)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR : 1 ≤ R := le_add_of_nonneg_right hs0
  have hy : ∀ i : t, ‖coefficientNormImpl.mvPolynomialEqAeval φ (i : ℂ ⊗[k] A)‖ ≤ R := fun i =>
    le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (f := fun j : t => ‖coefficientNormImpl.mvPolynomialEqAeval φ (j : ℂ ⊗[k] A)‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i))
  obtain ⟨Φ', h0, hs⟩ := h (coefficientNormImpl.mvPolynomialEqAeval φ) R hR hy
  have hr : 0 < (B * R ^ c)⁻¹ := inv_pos.mpr (mul_pos hB (pow_pos (by linarith) c))
  refine ⟨(B * R ^ c)⁻¹, fun y => ((Φ' (y 0)).restrictScalars k).comp Algebra.TensorProduct.includeRight,
    hr, ?_, ?_⟩
  · ext x
    simp [h0, coefficientNormImpl.mulIdentity_714]
  · intro x
    have hg : ∀ s ∈ Metric.ball (0 : ℂ) (B * R ^ c)⁻¹,
        HasDerivAt (fun t => Φ' t (1 ⊗ₜ x)) (Φ' s ((∑ i, v i • coefficientNormImpl.toAffinePoint (δ i)) (1 ⊗ₜ x))) s :=
      fun s hs' => (hs s hs').1 _
    obtain ⟨ha, hd⟩ := coefficientNormImpl.metricStrictBound hg hr
    refine ⟨ha, hd.trans ?_⟩
    rw [h0]
    exact coefficientNormImpl.mulIdentity_82 δ v φ x

end ProjectiveVarieties
