module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace AlgebraMapCondition_3
open MvPolynomial Arithmetic.V.EffectiveForm

theorem aevalEqZero_66 {γ μ k L n : Type} [Field k] [CharZero k] [Field L] [CharZero L] [Algebra k L] [Fintype n]
    [DecidableEq n] {c : γ → k} (hc : gen c = ⊤) (Z : μ → L)
    (hZImpl : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range Z)) (algebraMap k L (c j)))
    {X : n → L} {B : Finset n} (hB : AlgebraicIndependent ℚ (Sum.elim Z fun t : B => X t))
    (R : n → MvPolynomial n k) (hInsertNotMem : ∀ l ∉ B, ∀ j ∉ insert l B, pderiv j (R l) = 0)
    (hR₀ : ∀ l ∉ B, aeval X (R l) = 0) (hR₁ : ∀ l ∉ B, aeval X (pderiv l (R l)) ≠ 0) (V : n → L)
    (hV : ∀ l ∉ B, ∑ j, aeval X (pderiv j (R l)) * V j = 0) (p : MvPolynomial n k) (hp : aeval X p = 0) :
    ∑ j, aeval X (pderiv j p) * V j = 0 := by
  classical
  obtain ⟨D, hD⟩ := FiniteOfAlgebraicIndependentOreTheory.existsDerivation_2 (E := ℚ) (C := L) (K := L) hB
    (Sum.elim (fun _ => (0 : L)) fun t : B => V t)
  have extInProof_22 : ∀ i, D (Z i) = 0 := fun i => by simpa using hD (Sum.inl i)
  have hDX : ∀ t ∈ B, D (X t) = V t := fun t ht => by simpa using hD (Sum.inr ⟨t, ht⟩)
  have hDrestrict : ∀ j, D (algebraMap k L (c j)) = 0 := fun j =>
    FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 D (S := Set.range Z) (by rintro _ ⟨i, rfl⟩; exact extInProof_22 i) (hZImpl j)
  have hValueEqZero_19 : ∀ f : k, D (algebraMap k L f) = 0 := by
    intro f
    have hf : f ∈ gen c := hc ▸ IntermediateField.mem_top
    exact FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 (D.compAlgebraMap k) (S := Set.range c)
      (by rintro _ ⟨j, rfl⟩; exact hDrestrict j) (x := f) (isAlgebraic_algebraMap (⟨f, hf⟩ : gen c))
  obtain ⟨v, hvImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.existsHeightOneSpectrumAsIdeal (E := ℚ) (C := k) (K := L) D hValueEqZero_19
  have hvX : ∀ j, v (X j) = V j := by
    intro l
    by_cases hl : l ∈ B
    · rw [hvImpl, hDX l hl]
    have h1 := FiniteOfAlgebraicIndependentOreTheory.mvPolynomialIdentity_18 v X (R l)
    rw [hR₀ l hl, map_zero] at h1
    have h0 : ∑ j, aeval X (pderiv j (R l)) * (v (X j) - V j) = 0 := by
      simp only [smul_eq_mul] at h1
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← h1, hV l hl, sub_zero]
    rw [Finset.sum_eq_single l] at h0
    · exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (hR₁ l hl))
    · intro j _ hjl
      by_cases hj : j ∈ B
      · rw [hvImpl, hDX j hj, sub_self, mul_zero]
      · rw [hInsertNotMem l hl j (by simp [hjl, hj]), map_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ l) h
  have h := FiniteOfAlgebraicIndependentOreTheory.mvPolynomialIdentity_18 v X p
  rw [hp, map_zero] at h
  simpa [hvX, smul_eq_mul] using h.symm

end AlgebraMapCondition_3
end Corollaries.LogCotangent
