module

public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.CorollariesCondition

@[expose] public section

namespace Corollaries.WeierstrassCurveBaseChangeTheory

open AbcStatement IsDedekindDomain NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma logBound_458 (W : WeierstrassCurve F) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v ∉ S, condExp v W ≤ 1) :
    heightOneSpectrumCondExp W ≤ (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
  unfold heightOneSpectrumCondExp
  gcongr
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun v hvImpl ↦ ?_]
  · refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [finsum_eq_if]
    split_ifs
    exacts [le_rfl, Real.log_natCast_nonneg _]
  · by_contra hvSImpl
    have h2 : condExp v W ≠ 2 := by have := hS v hvSImpl; omega
    simp [Function.mem_support, h2] at hvImpl

private lemma logLeG_2 {n g : ℕ} (h : n ≤ 2 ^ g) : log n ≤ g := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc log n ≤ log ((2 : ℝ) ^ g) :=
        Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast h)
    _ = g * log 2 := by rw [Real.log_pow]
    _ ≤ g * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    _ = g := mul_one _

private lemma logLeG_3 (S : Finset (HeightOneSpectrum (𝓞 F))) {g : ℕ}
    (hS : ∏ v ∈ S, Ideal.absNorm v.asIdeal ≤ 2 ^ g) :
    (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤ g := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hsum : ∑ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ) ≤ g := by
    rw [← Real.log_prod fun v _ ↦ by
      exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)]
    exact_mod_cast logLeG_2 hS
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  rw [div_le_iff₀ (by linarith)]
  nlinarith

private lemma logLeAdd_40 {g : ℕ} (h : (discr F).natAbs ≤ 2 ^ g) :
    1 + log |(discr F : ℝ)| ≤ g + 1 := by
  have := logLeG_2 h
  rw [Nat.cast_natAbs, Int.cast_abs] at this
  linarith

theorem logBoundFinrank : AckGtCondition_2 := by
  intro A hA F _ _ S g ⟨hD, hS⟩ j ⟨W, p, hΔ, hj, haddImpl, hp, hPowBound_90, hbig⟩
  subst hj
  have h := hA F W p hΔ hp hPowBound_90 hbig
  have ha := (logBound_458 W S haddImpl).trans (logLeG_3 S hS)
  have hl := logLeAdd_40 hD
  have hB : (0 : ℝ) ≤ corollariesInProof_60 A (finrank ℚ F) := Nat.cast_nonneg _
  unfold ackGt_4
  push_cast
  nlinarith

end Corollaries.WeierstrassCurveBaseChangeTheory
