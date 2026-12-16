module
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.FullImpl.MulLeMulOfNonnegLeftCeilMonoTheory.TsubLeTsubRightTsubLeSelfTheory

open ZeroFreeHalfPlane

theorem powBoundInProof_559 (A : ℕ) : ∃ c : ℕ, ∀ (sc : UltrafilterTendstoAtTopRepData) (ce : ℕ), 2 ≤ ce → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
    Θ ^ (-((A + 1 : ℕ) : ℝ)) + ((10 * r : ℝ≥0) : ℝ) * (ResidueFamilyEstimates.oneInProof sc 4 * √((r + 1 : ℕ) : ℝ)) +
        ((r : ℝ≥0) : ℝ) * ((1 + ((10 : ℝ≥0) : ℝ)) * (10 * √(sc.e * sc.T * ((r + 1 : ℕ) : ℝ)))) ≤
      Θ ^ (-(A : ℝ)) := by
  refine ⟨81 * (A + 4), ?_⟩
  intro sc ce hce he Θ r realInProof_61 hΘ hPowBound_3
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hy : Θ ^ (-(A : ℝ)) = (Θ ^ A)⁻¹ := by rw [Real.rpow_neg hFrameIdentity_4.le, Real.rpow_natCast]
  have hy1 : Θ ^ (-((A + 1 : ℕ) : ℝ)) = (Θ ^ (A + 1))⁻¹ := by rw [Real.rpow_neg hFrameIdentity_4.le, Real.rpow_natCast]
  have hc1 : ((10 * r : ℝ≥0) : ℝ) = 10 * r := by push_cast; ring
  have hc2Impl : ((r : ℝ≥0) : ℝ) = r := by simp
  have hc3 : ((10 : ℝ≥0) : ℝ) = 10 := by norm_num
  have hc4Impl : ((r + 1 : ℕ) : ℝ) = r + 1 := by push_cast; ring
  rw [hy, hy1, hc1, hc2Impl, hc3, hc4Impl]
  set Q := (Θ ^ A)⁻¹ with hQ
  have hAevalGtElim : 0 < Q := inv_pos.2 (pow_pos hFrameIdentity_4 A)
  have modularGroup : (0 : ℝ) < Θ ^ 4 := pow_pos hFrameIdentity_4 4
  set u := (Θ ^ 4)⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 modularGroup
  have hMulLeU : Θ * Θ * u ≤ 1 / 10000 := by
    have h4 : Θ * Θ * u = (Θ ^ 2)⁻¹ := by rw [hu]; field_simp
    rw [h4]
    have : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    simpa using this
  have hMulEqBy_219 : Θ * u ≤ 1 / 1000000 := by
    have h4 : Θ * u = (Θ ^ 3)⁻¹ := by rw [hu]; field_simp
    rw [h4]
    have : (1000000 : ℝ) ≤ Θ ^ 3 := by nlinarith
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    simpa using this
  have t1 : (Θ ^ (A + 1))⁻¹ ≤ Q / 100 := by
    rw [pow_succ, mul_inv, hQ]
    have : Θ⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hFrameIdentity_4 (by norm_num)]; simpa using hΘ
    have hQ' := hAevalGtElim.le
    rw [hQ] at hQ'
    nlinarith
  have hErrBound : ResidueFamilyEstimates.oneInProof sc 4 ≤ Q * u := by
    have isPreconnectedInProof_12 : Θ ^ (81 * (A + 4)) ≤ sc.T := hPowBound_3
    unfold ResidueFamilyEstimates.oneInProof
    have hExpEqBy_4 : -((1 / 3 : ℝ) ^ 4) = -(1 / 81 : ℝ) := by norm_num
    rw [hExpEqBy_4]
    calc sc.T ^ (-(1 / 81 : ℝ)) ≤ (Θ ^ (81 * (A + 4))) ^ (-(1 / 81 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos hFrameIdentity_4 _) isPreconnectedInProof_12 (by norm_num)
      _ = (Θ ^ (A + 4))⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hFrameIdentity_4.le, ← Real.rpow_natCast, ← Real.rpow_neg hFrameIdentity_4.le]
          congr 1
          push_cast
          ring
      _ = Q * u := by rw [pow_add, mul_inv]
  have hUnfoldIdentity_2 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 4 := Real.rpow_nonneg hT0Impl.le _
  have hsq1 : √((r : ℝ) + 1) ≤ Θ := by
    rw [Real.sqrt_le_left hFrameIdentity_4.le]
    nlinarith
  have hs1 : 0 ≤ √((r : ℝ) + 1) := Real.sqrt_nonneg _
  have t2 : 10 * (r : ℝ) * (ResidueFamilyEstimates.oneInProof sc 4 * √((r : ℝ) + 1)) ≤ Q / 1000 := by
    have h := mul_le_mul hErrBound hsq1 hs1 (mul_nonneg hAevalGtElim.le hu0.le)
    have h' : 10 * (r : ℝ) * (ResidueFamilyEstimates.oneInProof sc 4 * √((r : ℝ) + 1)) ≤ 10 * Θ * (Q * u * Θ) :=
      mul_le_mul (by linarith) h (mul_nonneg hUnfoldIdentity_2 hs1) (by linarith)
    have h'' : 10 * Θ * (Q * u * Θ) = 10 * Q * (Θ * Θ * u) := by ring
    rw [h''] at h'
    have := mul_le_mul_of_nonneg_left hMulLeU (by linarith : (0 : ℝ) ≤ 10 * Q)
    linarith
  have hEBound : sc.e * sc.T ≤ sc.T⁻¹ := by
    have h2 : sc.T ^ 2 ≤ sc.T ^ ce := pow_le_pow_right₀ coefficientNormInProof hce
    rw [he, inv_mul_le_iff₀ (pow_pos hT0Impl ce)]
    calc sc.T = sc.T ^ 2 * sc.T⁻¹ := by rw [sq, mul_assoc, mul_inv_cancel₀ hT0Impl.ne', mul_one]
      _ ≤ sc.T ^ ce * sc.T⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hT0Impl.le)
  have powLePowIffRightOfLtOne : sc.T⁻¹ ≤ (Θ ^ (2 * A + 10))⁻¹ := by
    have h1 : Θ ^ (2 * A + 10) ≤ Θ ^ (81 * (A + 4)) := pow_le_pow_right₀ hOneStrictBound_2 (by omega)
    exact inv_anti₀ (pow_pos hFrameIdentity_4 _) (h1.trans hPowBound_3)
  have hs2Impl : √(sc.e * sc.T * ((r : ℝ) + 1)) ≤ Q * u := by
    rw [Real.sqrt_le_left (mul_nonneg hAevalGtElim.le hu0.le)]
    have hr2Impl : (r : ℝ) + 1 ≤ Θ ^ 2 := by nlinarith
    have hMulEqMulNonneg_2 : 0 ≤ sc.e * sc.T := mul_nonneg sc.valuePos.le hT0Impl.le
    calc sc.e * sc.T * ((r : ℝ) + 1) ≤ (Θ ^ (2 * A + 10))⁻¹ * Θ ^ 2 :=
          mul_le_mul (hEBound.trans powLePowIffRightOfLtOne) hr2Impl (by linarith) (inv_nonneg.2 (pow_pos hFrameIdentity_4 _).le)
      _ = (Q * u) ^ 2 := by
          rw [hQ, hu]
          field_simp
          ring
  have t3Impl : (r : ℝ) * ((1 + 10) * (10 * √(sc.e * sc.T * ((r : ℝ) + 1)))) ≤ Q / 1000 := by
    have hs0 : 0 ≤ √(sc.e * sc.T * ((r : ℝ) + 1)) := Real.sqrt_nonneg _
    have h' : (r : ℝ) * ((1 + 10) * (10 * √(sc.e * sc.T * ((r : ℝ) + 1)))) ≤ Θ * (110 * (Q * u)) := by
      have := mul_le_mul_of_nonneg_left hs2Impl (by norm_num : (0 : ℝ) ≤ 110)
      exact mul_le_mul realInProof_61 (by linarith) (by positivity) (by linarith)
    have h'' : Θ * (110 * (Q * u)) = 110 * Q * (Θ * u) := by ring
    rw [h''] at h'
    have := mul_le_mul_of_nonneg_left hMulEqBy_219 (by linarith : (0 : ℝ) ≤ 110 * Q)
    linarith
  linarith

end ArtinLSeries.FullImpl.MulLeMulOfNonnegLeftCeilMonoTheory.TsubLeTsubRightTsubLeSelfTheory
