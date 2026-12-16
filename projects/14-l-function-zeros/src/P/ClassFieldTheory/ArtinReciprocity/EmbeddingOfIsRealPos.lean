import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

theorem embeddingOfIsRealPos_2 {E : Type} [Field E] [NumberField E] {𝔪 : Ideal (𝓞 E)} (hIdealDivisibility : 𝔪 ≠ ⊥)
    (w₀ : InfinitePlace E) (hw₀ : w₀.IsReal) :
    ∃ γ : 𝓞 E, γ ≠ 0 ∧ γ - 1 ∈ 𝔪 ∧ embedding_of_isReal hw₀ (γ : E) < 0 ∧
      ∀ w : InfinitePlace E, ∀ hw : w.IsReal, w ≠ w₀ → 0 < embedding_of_isReal hw (γ : E) := by
  classical
  obtain ⟨u, hu⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit E w₀
  set y : 𝓞 E := (u : 𝓞 E) with cardInProof_146
  have hy0 : y ≠ 0 := u.ne_zero
  have hpos : ∀ w : InfinitePlace E, 0 < w (y : E) := fun w =>
    InfinitePlace.pos_iff.mpr (by exact_mod_cast hy0)
  have hlt : ∀ w : InfinitePlace E, w ≠ w₀ → w (y : E) < 1 := fun w hw =>
    (Real.log_neg_iff (hpos w)).mp (hu w hw)
  have hgeImpl : 1 ≤ w₀ (y : E) := InfinitePlace.one_le_of_lt_one hy0 (fun z hz => hlt z hz)
  set N : ℕ := Ideal.absNorm 𝔪 with hN
  have hIdealIdentity_22 : (N : 𝓞 E) ∈ 𝔪 := Ideal.absNorm_mem 𝔪
  have hN1 : (1 : ℝ) ≤ N := by
    have : N ≠ 0 := fun h => hIdealDivisibility (Ideal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have logHeightLeFinrank : ∀ᶠ n : ℕ in Filter.atTop, ∀ w : InfinitePlace E, w ≠ w₀ →
      2 * (N : ℝ) * (w (y : E)) ^ (2 * n) < 1 := by
    rw [Filter.eventually_all]
    intro w
    by_cases hw : w = w₀
    · exact Filter.Eventually.of_forall (fun n h => absurd hw h)
    · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (w (y : E)) ^ 2) (by positivity)
        (by nlinarith [hpos w, hlt w hw])
      have ht2Impl := ht.const_mul (2 * (N : ℝ))
      rw [mul_zero] at ht2Impl
      refine ((tendsto_order.1 ht2Impl).2 1 one_pos).mono ?_
      intro n hn _
      rw [pow_mul]
      exact hn
  obtain ⟨n, hn⟩ := logHeightLeFinrank.exists
  have key : ∀ (w : InfinitePlace E) (hw : w.IsReal),
      embedding_of_isReal hw (((1 - 2 * (N : 𝓞 E) * y ^ (2 * n) : 𝓞 E)) : E) =
        1 - 2 * (N : ℝ) * (w (y : E)) ^ (2 * n) := by
    intro w hw
    have habs : (w (y : E)) ^ (2 * n) = (embedding_of_isReal hw (y : E)) ^ (2 * n) := by
      rw [← norm_embedding_of_isReal hw, Real.norm_eq_abs, pow_mul, pow_mul, sq_abs]
    have h2 : ((2 : 𝓞 E) : E) = 2 := map_ofNat (algebraMap (𝓞 E) E) 2
    rw [habs]
    push_cast
    simp [map_sub, map_mul, map_pow, map_natCast, h2, map_ofNat]
  have hneg : embedding_of_isReal hw₀ (((1 - 2 * (N : 𝓞 E) * y ^ (2 * n) : 𝓞 E)) : E) < 0 := by
    rw [key]
    have h1 : (1 : ℝ) ≤ (w₀ (y : E)) ^ (2 * n) := one_le_pow₀ hgeImpl
    nlinarith
  refine ⟨1 - 2 * (N : 𝓞 E) * y ^ (2 * n), ?_, ?_, hneg, ?_⟩
  · intro h
    rw [h] at hneg
    simp at hneg
  · have : (1 - 2 * (N : 𝓞 E) * y ^ (2 * n)) - 1 = (N : 𝓞 E) * (-(2 * y ^ (2 * n))) := by ring
    rw [this]
    exact 𝔪.mul_mem_right _ hIdealIdentity_22
  · intro w hw hNeInProof
    rw [key]
    linarith [hn w hNeInProof]

end

end ArtinReciprocity

end DeductionImpl
