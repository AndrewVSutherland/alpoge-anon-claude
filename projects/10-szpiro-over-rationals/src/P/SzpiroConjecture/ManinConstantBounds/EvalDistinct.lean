module
public import P.SzpiroConjecture.ManinConstantBounds.CorollariesCondition

@[expose] public section

namespace Corollaries

open Real UpperHalfPlane

private lemma zEqAdd {z w : ℂ}
    (h : Function.Periodic.qParam 1 z = Function.Periodic.qParam 1 w) : ∃ n : ℤ, z = w + n := by
  unfold Function.Periodic.qParam at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨n, ?_⟩
  have hπ : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have key : 2 * π * Complex.I * z = 2 * π * Complex.I * (w + n) := by
    simp only [Complex.ofReal_one, div_one] at hn
    linear_combination hn
  exact mul_left_cancel₀ hπ key

theorem evalEqCountable_2 {B : Polynomial ℂ} (hB : B ≠ 0) :
    {σ : ℍ | B.eval (Function.Periodic.qParam 1 σ) = 0}.Countable := by
  have hfin := Polynomial.finite_setOfPred_isRoot hB
  have hsub : {z : ℂ | B.eval (Function.Periodic.qParam 1 z) = 0} ⊆
      ⋃ ρ ∈ {x | B.IsRoot x}, Function.Periodic.qParam 1 ⁻¹' {ρ} := fun z hz =>
    Set.mem_biUnion (x := Function.Periodic.qParam 1 z) hz (Set.mem_singleton _)
  have hT : {z : ℂ | B.eval (Function.Periodic.qParam 1 z) = 0}.Countable := by
    refine Set.Countable.mono hsub (hfin.countable.biUnion fun ρ _ => ?_)
    rcases (Function.Periodic.qParam 1 ⁻¹' {ρ}).eq_empty_or_nonempty with he | ⟨w, hw⟩
    · exact he ▸ Set.countable_empty
    · refine (Set.countable_range fun n : ℤ => w + n).mono fun z hz => ?_
      obtain ⟨n, hn⟩ := zEqAdd
        ((Set.mem_singleton_iff.mp hz).trans (Set.mem_singleton_iff.mp hw).symm)
      exact ⟨n, hn.symm⟩
  exact hT.preimage UpperHalfPlane.coe_injective

theorem evalDistinct_11 (M : ℕ) (hM : 1 ≤ M) (B : Polynomial ℂ) (hB : B.eval 0 = 1) :
    ∃ Y : ℝ, 1 / (8 * (M : ℝ) ^ 2) ≤ Y ∧ Y ≤ 1 / (4 * (M : ℝ) ^ 2) ∧
      ∀ τ : ℍ, τ.im = Y → B.eval (Function.Periodic.qParam 1 τ) ≠ 0 ∧
        B.eval (Function.Periodic.qParam 1 (matrixDetFinTwo M • τ : ℍ)) ≠ 0 := by
  have hB0 : B ≠ 0 := by
    rintro rfl
    simp at hB
  have hS := evalEqCountable_2 hB0
  have hUnivGtGood := (hS.image UpperHalfPlane.im).union
    ((hS.preimage (MulAction.injective (matrixDetFinTwo M))).image UpperHalfPlane.im)
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlt : 1 / (8 * (M : ℝ) ^ 2) < 1 / (4 * (M : ℝ) ^ 2) := by
    apply one_div_lt_one_div_of_lt <;> nlinarith
  obtain ⟨Y, hY, hSdiffNonempty⟩ := Set.sdiff_nonempty.mpr fun h =>
    (not_le.mpr hlt) (Cardinal.Real.Icc_countable_iff.mp (hUnivGtGood.mono h))
  exact ⟨Y, hY.1, hY.2, fun τ hτ =>
    ⟨fun h => hSdiffNonempty (Or.inl ⟨τ, h, hτ⟩), fun h => hSdiffNonempty (Or.inr ⟨τ, h, hτ⟩)⟩⟩

end Corollaries
