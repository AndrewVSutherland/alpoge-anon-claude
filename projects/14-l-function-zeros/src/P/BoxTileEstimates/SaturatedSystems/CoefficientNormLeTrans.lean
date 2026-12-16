module
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants

@[expose] public section

noncomputable section

namespace ArtinLSeries.FullImpl.MulLeMulOfNonnegLeftCeilMonoTheory.TsubLeTsubRightTsubLeSelfTheory

open ZeroFreeHalfPlane

theorem logBound_36 (sc : UltrafilterTendstoAtTopRepData) : (7 : ℝ) ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.expLeAdd
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.naturalInProof P hP
  exact h7.trans (sc.existsComputableEffectiveCase P hP).2

theorem coefficientNormOneLePow {c c' : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (hcc : c ≤ c') (h : SubringOrderExponentTestData c' sc g sc.T) :
    SubringOrderExponentTestData c sc g sc.T := by
  obtain ⟨h1, h2, h3, h4, h5, h6Impl, h7, h8Impl⟩ := h
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have isPreconnectedInProof_12 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ hT hcc
  have hpowImpl : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := by
    rcases Nat.eq_zero_or_pos c' with h0 | h0
    · have hc0 : c = 0 := by omega
      rw [hc0, h0]
    · have hPowBound_72 : sc.T ≤ g.β := le_trans (le_self_pow₀ hT (by omega)) h3
      have h1Impl : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
      exact pow_le_pow_right₀ h1Impl hcc
  refine ⟨h1, h2, isPreconnectedInProof_12.trans h3, hpowImpl.trans h4, hpowImpl.trans h5, h6Impl, ?_, h8Impl⟩
  intro P hP
  obtain ⟨hP1, hP2⟩ := h7 P hP
  refine ⟨hP1, hP2.trans ?_⟩
  have hinv : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (pow_pos hT0Impl c) isPreconnectedInProof_12
  have h0 : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_left (by linarith) h0

theorem coefficientNormLeTrans_3 {c c' : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (hcc : c ≤ c') (h : ParWidthFactorialBoundTestData c' sc g) : ParWidthFactorialBoundTestData c sc g := by
  obtain ⟨⟨he, hβ⟩, hw⟩ := h
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith [sc.tEqLeSelfPowLe]
  exact ⟨⟨he.trans (inv_anti₀ (pow_pos hT0Impl c) (pow_le_pow_right₀ hT hcc)), hβ⟩, coefficientNormOneLePow hcc hw⟩

end ArtinLSeries.FullImpl.MulLeMulOfNonnegLeftCeilMonoTheory.TsubLeTsubRightTsubLeSelfTheory
