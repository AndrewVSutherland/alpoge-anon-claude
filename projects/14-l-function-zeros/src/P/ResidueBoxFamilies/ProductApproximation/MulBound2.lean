module
public import P.ResidueBoxFamilies.ProductApproximation.Base

@[expose] public section

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.BaseSqrtLeLeftTheory.Base

variable {T h Y carrierInProof_13 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y carrierInProof_13 Θ η s c K n)
include b

theorem rangeInclusion_5 {R₀ a ρ rr o C₁ : ℝ} (ha : a = 7 / 5 * h) (algebraMapInProof_148 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ)
    (hR₀ : R₀ ≤ a * ρ * (12 * K * Θ ^ 4) + 3) (hRrNonneg : 0 ≤ rr) (hrrImpl : rr ≤ carrierInProof_13) (hONonneg_2 : 0 ≤ o) (hPrimrecSuccIdentity : o ≤ 1)
    (hC₁ : |C₁| ≤ K) : R₀ / (a * ρ) + C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1) ≤ Θ ^ 6 := by
  subst ha
  have hT := b.tEqLeSelfPowLe
  have hT0Impl := b.tPosInProof
  have hT2Impl : T ^ 2 ≤ T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hmarkedImpl : 100 * T ≤ h := by linarith [b.hPowLeH, mul_le_mul_of_nonneg_right hT hT0Impl.le]
  have hMulEqMulLeMulOfNonnegLeft_14 : h * 1 ≤ h * ρ := mul_le_mul_of_nonneg_left algebraMapInProof_148 (by linarith)
  have hpos : 0 < 7 / 5 * h * ρ := by nlinarith
  have hinv : 1 / (7 / 5 * h * ρ) ≤ 1 / (2 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hMulIdentity_414 : 1 / (2 * T) = T⁻¹ / 2 := by ring
  have hΘ := b.leTransLe
  have hPowEqAddBound_3 : 2 * K ^ 2 ≤ Θ := by linarith [b.hPowLeC, b.addBound_15, b.hLe_14, sq_nonneg K]
  have hr1 : 0 ≤ rr + 1 := by linarith
  have ht0Impl := Real.sqrt_nonneg (rr + 1)
  have ht2Impl := Real.sq_sqrt hr1
  have hK0 : 0 ≤ K := by linarith [b.hOneLeK]
  have hAevalGt_2 : K * Real.sqrt (rr + 1) ≤ Θ := by
    by_contra hc
    push_neg at hc
    have hm := mul_lt_mul'' hc hc (by linarith) (by linarith)
    have e : K * Real.sqrt (rr + 1) * (K * Real.sqrt (rr + 1)) = K ^ 2 * Real.sqrt (rr + 1) ^ 2 := by ring
    rw [ht2Impl] at e
    have hA : K ^ 2 * (rr + 1) ≤ K ^ 2 * (2 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith [b.hLe_14]) (sq_nonneg K)
    have hB : 2 * K ^ 2 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hPowEqAddBound_3 (by linarith)
    nlinarith
  have hInvNonnegIdentity_3 : 0 ≤ T⁻¹ := inv_nonneg.mpr hT0Impl.le
  have hClosedBallMembership : 0 ≤ Real.sqrt (rr + 1) * o + T⁻¹ := by positivity
  have hC : C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1) ≤ K * (Real.sqrt (rr + 1) * o + T⁻¹ + 1) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by linarith)).trans
      (mul_le_mul_of_nonneg_right hC₁ (by linarith))
  have hMulInvCancelIdentity : T⁻¹ ≤ 1 := by
    nlinarith [mul_inv_cancel₀ (ne_of_gt hT0Impl), mul_nonneg (by linarith : (0 : ℝ) ≤ T - 1) hInvNonnegIdentity_3]
  have hSqrtEqMulLeMulOfNonnegRight : K * Real.sqrt (rr + 1) * o ≤ Θ * o := mul_le_mul_of_nonneg_right hAevalGt_2 hONonneg_2
  have hOneLeMul_2 : K * T⁻¹ ≤ K * 1 := mul_le_mul_of_nonneg_left hMulInvCancelIdentity hK0
  have h3 : 3 ≤ 7 / 5 * h * ρ := by nlinarith
  have hR : R₀ / (7 / 5 * h * ρ) ≤ 12 * K * Θ ^ 4 + 1 := by
    rw [div_le_iff₀ hpos]; nlinarith
  have hPowEqMulLeMulOfNonnegRight_20 : K * Θ ^ 4 ≤ Θ * Θ ^ 4 := mul_le_mul_of_nonneg_right b.kBound_4 (by positivity)
  have hSqrtBound_4 : Θ ≤ Θ ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have expInProof_148 : 16 * Θ ^ 5 ≤ Θ * Θ ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e5 : Θ * Θ ^ 4 = Θ ^ 5 := by ring
  have e6 : Θ * Θ ^ 5 = Θ ^ 6 := by ring
  nlinarith [b.kBound_4]

theorem sqrtLePow_10 {a ρ rr o C₁ : ℝ} (ha : a = 7 / 5 * h) (algebraMapInProof_148 : 1 ≤ ρ) (hRrNonneg : 0 ≤ rr) (hrrImpl : rr ≤ carrierInProof_13)
    (hONonneg_2 : 0 ≤ o) (hC₁ : |C₁| ≤ K) :
    C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (a * ρ)) ≤ Θ * o + T ^ (-(9 / 10 : ℝ)) := by
  subst ha
  have hT := b.tEqLeSelfPowLe
  have hT0Impl := b.tPosInProof
  have hT2Impl : T ^ 2 ≤ T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hmarkedImpl : 100 * T ≤ h := by linarith [b.hPowLeH, mul_le_mul_of_nonneg_right hT hT0Impl.le]
  have hMulEqMulLeMulOfNonnegLeft_14 : h * 1 ≤ h * ρ := mul_le_mul_of_nonneg_left algebraMapInProof_148 (by linarith)
  have hpos : 0 < 7 / 5 * h * ρ := by nlinarith
  have hinv : 1 / (7 / 5 * h * ρ) ≤ 1 / (2 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hMulIdentity_414 : 1 / (2 * T) = T⁻¹ / 2 := by ring
  have hΘ := b.leTransLe
  have hPowEqAddBound_3 : 2 * K ^ 2 ≤ Θ := by linarith [b.hPowLeC, b.addBound_15, b.hLe_14, sq_nonneg K]
  have hr1 : 0 ≤ rr + 1 := by linarith
  have ht0Impl := Real.sqrt_nonneg (rr + 1)
  have ht2Impl := Real.sq_sqrt hr1
  have hK0 : 0 ≤ K := by linarith [b.hOneLeK]
  have hAevalGt_2 : K * Real.sqrt (rr + 1) ≤ Θ := by
    by_contra hc
    push_neg at hc
    have hm := mul_lt_mul'' hc hc (by linarith) (by linarith)
    have e : K * Real.sqrt (rr + 1) * (K * Real.sqrt (rr + 1)) = K ^ 2 * Real.sqrt (rr + 1) ^ 2 := by ring
    rw [ht2Impl] at e
    have hA : K ^ 2 * (rr + 1) ≤ K ^ 2 * (2 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith [b.hLe_14]) (sq_nonneg K)
    have hB : 2 * K ^ 2 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hPowEqAddBound_3 (by linarith)
    nlinarith
  have hInvNonnegIdentity_3 : 0 ≤ T⁻¹ := inv_nonneg.mpr hT0Impl.le
  have hClosedBallMembership : 0 ≤ Real.sqrt (rr + 1) * o + T⁻¹ := by positivity
  have hC : C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (7 / 5 * h * ρ)) ≤
      K * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (7 / 5 * h * ρ)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hC₁ (by positivity))
  have hSqrtEqMulLeMulOfNonnegRight : K * Real.sqrt (rr + 1) * o ≤ Θ * o := mul_le_mul_of_nonneg_right hAevalGt_2 hONonneg_2
  have infinitePlaceInProof_44 : K * (1 / (7 / 5 * h * ρ)) ≤ K * (T⁻¹ / 2) := mul_le_mul_of_nonneg_left (hinv.trans hMulIdentity_414.le) hK0
  have hs : Θ ≤ s := by simpa using b.powLeS_6 (k := 1) (by norm_num)
  have hs2Impl : s ≤ s ^ 10000 := b.sLePow_4 (by norm_num)
  have hEquivIdentity : s ^ 10000 = T ^ (1 / 10 : ℝ) := by rw [b.powMemMul_5]; norm_num
  have hMulEqAddBound : 2 * K ≤ Θ := by nlinarith [b.hPowLeC, b.addBound_15, b.hLe_14, b.hOneLeK]
  have hPowIdentity_553 : 2 * K * T⁻¹ ≤ T ^ (1 / 10 : ℝ) * T⁻¹ :=
    mul_le_mul_of_nonneg_right (by linarith) hInvNonnegIdentity_3
  have hpowImpl : T ^ (-(9 / 10 : ℝ)) = T ^ (1 / 10 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hT0Impl]; norm_num
  have eK : K * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (7 / 5 * h * ρ)) =
      K * Real.sqrt (rr + 1) * o + K * T⁻¹ + K * (1 / (7 / 5 * h * ρ)) := by ring
  have submoduleGt_4 : K * (T⁻¹ / 2) = K * T⁻¹ / 2 := by ring
  have hMulEqMulNonneg_94 : 0 ≤ K * T⁻¹ := mul_nonneg hK0 hInvNonnegIdentity_3
  rw [hpowImpl]
  linarith

theorem mulBoundInProof_262 {a ρ : ℝ} (ha : a = 7 / 5 * h) (algebraMapInProof_148 : 1 ≤ ρ) : 2 / (a * ρ) ≤ T⁻¹ := by
  subst ha
  have hT := b.tEqLeSelfPowLe
  have hT0Impl := b.tPosInProof
  have hT2Impl : T ^ 2 ≤ T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hmarkedImpl : 100 * T ≤ h := by linarith [b.hPowLeH, mul_le_mul_of_nonneg_right hT hT0Impl.le]
  have hMulEqMulLeMulOfNonnegLeft_14 : h * 1 ≤ h * ρ := mul_le_mul_of_nonneg_left algebraMapInProof_148 (by linarith)
  have hpos : 0 < 7 / 5 * h * ρ := by nlinarith
  have hinv : 1 / (7 / 5 * h * ρ) ≤ 1 / (2 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hMulIdentity_414 : 1 / (2 * T) = T⁻¹ / 2 := by ring
  calc 2 / (7 / 5 * h * ρ) = 2 * (1 / (7 / 5 * h * ρ)) := by ring
    _ ≤ 2 * (T⁻¹ / 2) := by linarith
    _ = T⁻¹ := by ring

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.BaseSqrtLeLeftTheory.Base
