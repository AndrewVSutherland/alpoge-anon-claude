module

public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.CorollariesCondition

@[expose] public section

namespace Corollaries.WeierstrassCurveBaseChangeTheory

open Finset Real

private noncomputable def maxInProof_71 (a : ℤ) : ℝ := (max 1 ((a : ℝ) ^ 2))⁻¹

private lemma maxNonneg_6 (a : ℤ) : 0 ≤ maxInProof_71 a := by
  unfold maxInProof_71
  positivity

private lemma maxEqPow_5 {a : ℤ} (ha : a ≠ 0) : maxInProof_71 a = 1 / (a : ℝ) ^ 2 := by
  have : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact one_le_pow₀ (by exact_mod_cast Int.one_le_abs ha)
  rw [maxInProof_71, max_eq_right this, one_div]

private lemma hasSumInProof_5 : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two

private lemma hasSumMax : HasSum maxInProof_71 (1 + π ^ 2 / 6 + π ^ 2 / 6) := by
  refine HasSum.of_nat_of_neg_add_one ((hasSum_nat_add_iff' 1).mp ?_) ?_
  · convert hasSumInProof_5 using 1
    · ext n
      rw [maxEqPow_5 (by omega)]
      push_cast
      ring
    · simp [maxInProof_71]
  · convert hasSumInProof_5 using 1
    ext n
    rw [maxEqPow_5 (by omega)]
    push_cast
    ring

private lemma normLeMax_19 (n : Fin 2 → ℤ) {k : ℕ} (hk : 4 ≤ k) :
    (‖n‖ ^ k)⁻¹ ≤ maxInProof_71 (n 0) * maxInProof_71 (n 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [zero_pow (by omega : k ≠ 0)] using
      mul_nonneg (maxNonneg_6 0) (maxNonneg_6 0)
  have hle (i : Fin 2) : |(n i : ℝ)| ≤ ‖n‖ := by
    simpa [Int.norm_eq_abs] using norm_le_pi_norm n i
  have honeImpl : 1 ≤ ‖n‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact (show (1 : ℝ) ≤ |(n i : ℝ)| by exact_mod_cast Int.one_le_abs hi).trans (hle i)
  have hsq (i : Fin 2) : max 1 ((n i : ℝ) ^ 2) ≤ ‖n‖ ^ 2 := by
    refine max_le (one_le_pow₀ honeImpl) ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hle i) 2
  have hprodImpl : max 1 ((n 0 : ℝ) ^ 2) * max 1 ((n 1 : ℝ) ^ 2) ≤ ‖n‖ ^ k :=
    calc _ ≤ ‖n‖ ^ 2 * ‖n‖ ^ 2 := mul_le_mul (hsq 0) (hsq 1) (by positivity) (by positivity)
      _ = ‖n‖ ^ 4 := by ring
      _ ≤ ‖n‖ ^ k := pow_le_pow_right₀ honeImpl hk
  rw [maxInProof_71, maxInProof_71, ← mul_inv]
  exact inv_anti₀ (by positivity) hprodImpl

private lemma maxBound_114 (s : Finset ℤ) : ∑ a ∈ s, maxInProof_71 a ≤ 5 := by
  refine (sum_le_hasSum s (fun a _ ↦ maxNonneg_6 a) hasSumMax).trans ?_
  nlinarith [pi_lt_d2, pi_pos]

theorem tsumLeOfSumLePair : CorollariesCondition_313 := by
  intro k hk
  refine Real.tsum_le_of_sum_le (fun n ↦ by positivity) fun s ↦ ?_
  let pair : (Fin 2 → ℤ) → ℤ × ℤ := fun n ↦ (n 0, n 1)
  have hinj : Set.InjOn pair s := fun a _ b _ h ↦ by
    simp only [pair, Prod.mk.injEq] at h
    funext i
    fin_cases i
    exacts [h.1, h.2]
  have hsub : s.image pair ⊆ s.image (· 0) ×ˢ s.image (· 1) := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hn, mem_image_of_mem _ hn⟩
  calc ∑ n ∈ s, (‖n‖ ^ k)⁻¹ ≤ ∑ n ∈ s, maxInProof_71 (n 0) * maxInProof_71 (n 1) :=
        sum_le_sum fun n _ ↦ normLeMax_19 n hk
    _ = ∑ p ∈ s.image pair, maxInProof_71 p.1 * maxInProof_71 p.2 := 
        (sum_image (f := fun p : ℤ × ℤ ↦ maxInProof_71 p.1 * maxInProof_71 p.2) hinj).symm
    _ ≤ ∑ p ∈ s.image (· 0) ×ˢ s.image (· 1), maxInProof_71 p.1 * maxInProof_71 p.2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
          mul_nonneg (maxNonneg_6 _) (maxNonneg_6 _)
    _ = (∑ a ∈ s.image (· 0), maxInProof_71 a) * ∑ b ∈ s.image (· 1), maxInProof_71 b := by
        rw [sum_product, sum_mul_sum]
    _ ≤ 5 * 5 := mul_le_mul (maxBound_114 _) (maxBound_114 _)
        (sum_nonneg fun a _ ↦ maxNonneg_6 a) (by norm_num)
    _ = 25 := by norm_num

end Corollaries.WeierstrassCurveBaseChangeTheory
