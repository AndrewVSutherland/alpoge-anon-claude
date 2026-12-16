module
public import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariantsCondition4

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries Matrix
open scoped MatrixGroups

namespace ArithmeticVariantsCondition_57

theorem zModMembership_7 {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {g : SL(2, ZMod p)} (hg : g ∈ zMod_21 J) : -g ∈ zMod_21 J := by
  simp only [zMod_21, Finset.mem_filter, Finset.mem_univ, true_and,
    Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_inj] at hg ⊢
  rcases hg with h | h
  · exact Or.inl h
  · exact Or.inr (neg_eq_iff_eq_neg.mpr h)

theorem dotProductSmulSmulDotProductEq {p : ℕ} [Fact p.Prime] {β β' : ZMod p} {v v' : Fin 3 → ZMod p}
    (hvImpl : v ⬝ᵥ v ≠ 0) (hlen : v' ⬝ᵥ v' = v ⬝ᵥ v) (h : β • v = β' • v') : β' = β ∨ β' = -β := by
  have hd : (β • v) ⬝ᵥ (β • v) = (β' • v') ⬝ᵥ (β' • v') := by rw [h]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hlen] at hd
  have hsq : β' ^ 2 = β ^ 2 := by
    apply mul_right_cancel₀ hvImpl
    linear_combination -hd
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

end ArithmeticVariantsCondition_57

open ArithmeticVariantsCondition_57 in
theorem hgRoot : ArithmeticVariantsCondition_57 := by
  intro hinj p _ hp J htrImpl hdetImpl g hg g' hg' v v' hvImpl hlen h10Impl hZeroLeIdentity_2 hq hvv
  rcases dotProductSmulSmulDotProductEq hvImpl hlen hvv with hβ | hβ
  · have hc : g' 1 0 = g 1 0 := _root_.inv_inj.mp hβ
    have ha : g' 0 0 = g 0 0 := by
      rw [hc] at hq
      exact ((div_left_inj' h10Impl).mp hq).symm
    refine Or.inl ⟨(hinj p hp J htrImpl hdetImpl g hg g' hg' ha.symm hc.symm).symm, ?_⟩
    rw [hβ] at hvv
    exact (smul_right_injective _ (inv_ne_zero h10Impl) hvv).symm
  · have hc : g' 1 0 = -g 1 0 := by rw [← _root_.inv_inj, inv_neg, hβ]
    have ha : g' 0 0 = -g 0 0 := by
      rw [hc, div_neg, eq_neg_iff_add_eq_zero, ← add_div, div_eq_zero_iff] at hq
      rcases hq with hq | hq
      · linear_combination hq
      · exact absurd hq h10Impl
    have hng := zModMembership_7              hg
    refine Or.inr ⟨(hinj p hp J htrImpl hdetImpl (-g) hng g' hg' ?_ ?_).symm, ?_⟩
    · simp [Matrix.SpecialLinearGroup.coe_neg, ha]
    · simp [Matrix.SpecialLinearGroup.coe_neg, hc]
    · rw [hβ, neg_smul, ← smul_neg] at hvv
      have := (smul_right_injective _ (inv_ne_zero h10Impl) hvv)
      rw [this, neg_neg]

end Arithmetic.Variants.ModularFormHeights
