module
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition

@[expose] public section

noncomputable section

namespace ArtinLSeries.Base.BaseRpowMulTheory

open ZeroFreeHalfPlane ArtinLSeries.ResidueFamilyEstimates

theorem addBound_311 (sc : UltrafilterTendstoAtTopRepData) (hscImpl : TendstoNhdsCondition sc) (ϖ : ℝ) (hϖ : sc.T ≤ ϖ) :
    3 * (4 * oneInProof sc 5 + 20 * oneInProof sc 5 + 100 / ϖ) ≤ oneInProof sc 6 := by
  have hT0Impl : (10 : ℝ) ^ 5000 ≤ sc.T := hscImpl.1
  have hLtOfLtOfLeIdentity : 0 < sc.T := lt_of_lt_of_le (by positivity) hT0Impl
  set u : ℝ := sc.T ^ (1 / 729 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hLtOfLtOfLeIdentity _
  have hpowImpl : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 729) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hLtOfLtOfLeIdentity.le]
    congr 1
    ring
  have hExpIdentity_6 : oneInProof sc 5 = (u ^ 3)⁻¹ := by
    rw [← hpowImpl, ← Real.rpow_neg hLtOfLtOfLeIdentity.le]
    unfold oneInProof
    norm_num
  have hValueNonneg_40 : oneInProof sc 6 = (u ^ 1)⁻¹ := by
    rw [← hpowImpl, ← Real.rpow_neg hLtOfLtOfLeIdentity.le]
    unfold oneInProof
    norm_num
  have hTuImpl : sc.T = u ^ 729 := by
    rw [← hpowImpl]
    norm_num
  have hLeAddSelfIdentity : (20 : ℝ) ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h1 : u ^ 729 < 20 ^ 729 := pow_lt_pow_left₀ hlt hu0.le (by norm_num)
    have h2 : (20 : ℝ) ^ 729 ≤ (10 ^ 2) ^ 729 := pow_le_pow_left₀ (by norm_num) (by norm_num) 729
    have h3 : ((10 : ℝ) ^ 2) ^ 729 < 10 ^ 5000 := by
      rw [← pow_mul]
      exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
    have hTT : sc.T < sc.T :=
      calc sc.T = u ^ 729 := hTuImpl
        _ < 20 ^ 729 := h1
        _ ≤ (10 ^ 2) ^ 729 := h2
        _ < 10 ^ 5000 := h3
        _ ≤ sc.T := hT0Impl
    exact lt_irrefl _ hTT
  have hu3 : u ^ 3 ≤ ϖ := by
    refine le_trans ?_ hϖ
    rw [hTuImpl]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have hPowIdentity_436 : 0 < u ^ 3 := by positivity
  have hmarkedImpl : 100 / ϖ ≤ 100 * (u ^ 3)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hPowIdentity_436 hu3) (by norm_num)
  have hu2 : (400 : ℝ) ≤ u ^ 2 := by nlinarith
  have hinv2 : (u ^ 2)⁻¹ ≤ (400 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hu2
  have hx : 372 * (u ^ 3)⁻¹ ≤ (u ^ 1)⁻¹ := by
    have e1 : 372 * (u ^ 3)⁻¹ = (372 * (u ^ 2)⁻¹) * (u ^ 1)⁻¹ := by
      rw [show u ^ 3 = u ^ 2 * u ^ 1 by ring, mul_inv]
      ring
    rw [e1]
    have hPowEqBy_340 : 372 * (u ^ 2)⁻¹ ≤ 1 := by
      have : (372 : ℝ) * (400 : ℝ)⁻¹ ≤ 1 := by norm_num
      nlinarith
    calc (372 * (u ^ 2)⁻¹) * (u ^ 1)⁻¹ ≤ 1 * (u ^ 1)⁻¹ :=
          mul_le_mul_of_nonneg_right hPowEqBy_340 (by positivity)
      _ = (u ^ 1)⁻¹ := one_mul _
  rw [hExpIdentity_6, hValueNonneg_40]
  linarith

end ArtinLSeries.Base.BaseRpowMulTheory
