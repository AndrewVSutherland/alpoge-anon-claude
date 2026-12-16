module
public import P.ResidueBoxFamilies.ProductApproximation.Base

@[expose] public section

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.BaseSqrtLeLeftTheory.Base

variable {T h Y carrierInProof_13 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y carrierInProof_13 Θ η s c K n)
include b

set_option maxHeartbeats 400000 in
theorem sqrtBound_13 {C₃ intermediateFieldIndepConditionMap e7Impl r rr o a ρ ε m C : ℝ} (hValuePos_31 : |C₃| ≤ K) (h9Impl : Θ ^ 100 * intermediateFieldIndepConditionMap ≤ η) (hValueNonneg_56 : e7Impl ≤ intermediateFieldIndepConditionMap)
    (hValueNonneg_146 : 0 ≤ e7Impl) (hr0 : 0 ≤ r) (hr : r ≤ n) (hRrNonneg : 0 ≤ rr) (hrrImpl : rr ≤ carrierInProof_13) (hONonneg_2 : 0 ≤ o)
    (hOLePow : o ≤ T ^ (-(1 / 2 : ℝ))) (ha : a = 7 / 5 * h) (algebraMapInProof_148 : 1 ≤ ρ) (hε : 0 ≤ ε) (hm : 1 ≤ m) (hC : |C₃| ≤ C) :
    (C₃ * (ε + 2 / T) + C₃ * e7Impl + C₃ * η * Real.sqrt (r * carrierInProof_13) + C₃ * Real.sqrt (rr + 1) * o + C₃ * T⁻¹) * m +
        C₃ * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + e7Impl) ≤ (C * ε + Real.sqrt η) * m := by
  have hK' : C₃ ≤ K := (le_abs_self C₃).trans hValuePos_31
  have arithmeticSubmoduleMatrix_87 : C₃ ≤ C := (le_abs_self C₃).trans hC
  have key : ∀ x : ℝ, 0 ≤ x → C₃ * x ≤ K * x := fun x hx => mul_le_mul_of_nonneg_right hK' hx
  have hK1 := b.hOneLeK
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hΘ := b.leTransLe
  have cardInProof_129 := b.hLe_20
  have hEInProof_7 := b.hLe_14
  have hT := b.tPosInProof
  have powLePowIffRightOfLtOne := b.powBoundInProof_313
  have hT0Impl : 0 ≤ T⁻¹ := inv_nonneg.mpr hT.le
  have hη := b.hValuePos_2
  have hq0Impl : 0 ≤ Real.sqrt (rr + 1) := Real.sqrt_nonneg _
  have hq : Real.sqrt (rr + 1) ≤ Θ + 1 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith only [hrrImpl, hEInProof_7, hΘ, hRrNonneg]
  have hTBound_3 : 2 * (Θ + 1) ≤ Θ ^ 2 := by nlinarith only [hΘ]
  have hKInclusion : K ≤ K * Θ ^ 2 := le_mul_of_one_le_right hK0 (by nlinarith only [hΘ])
  have t1 : C₃ * (ε + 2 / T) ≤ C * ε + Real.sqrt η / 100 := by
    have h2 : C₃ * (2 / T) ≤ Real.sqrt η / 100 := by
      have h1 : C₃ * (2 / T) ≤ (2 * K) * T ^ (-(1 / 2 : ℝ)) := by
        calc C₃ * (2 / T) ≤ K * (2 / T) := key _ (div_nonneg (by norm_num) hT.le)
          _ = (2 * K) * T⁻¹ := by ring
          _ ≤ (2 * K) * T ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left powLePowIffRightOfLtOne (by linarith)
      exact h1.trans (b.powLeSqrt_2 (by linarith only [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Θ ^ 2 by nlinarith only [hΘ]) hK0]))
    rw [mul_add]; linarith only [h2, mul_le_mul_of_nonneg_right arithmeticSubmoduleMatrix_87 hε]
  have mapMulMulNeZeroEq : C₃ * e7Impl ≤ Real.sqrt η / 100 := (key e7Impl hValueNonneg_146).trans (b.mulLeSqrt h9Impl hValueNonneg_56 hValueNonneg_146)
  have t3Impl : C₃ * η * Real.sqrt (r * carrierInProof_13) ≤ Real.sqrt η / 100 := by
    have hs : Real.sqrt (r * carrierInProof_13) ≤ carrierInProof_13 := by
      have realInProof_61 : r ≤ carrierInProof_13 := hr.trans b.addBound_6
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_right realInProof_61 (by linarith : (0 : ℝ) ≤ carrierInProof_13)]
    calc C₃ * η * Real.sqrt (r * carrierInProof_13) = C₃ * (η * Real.sqrt (r * carrierInProof_13)) := by ring
      _ ≤ K * (η * Real.sqrt (r * carrierInProof_13)) := key _ (mul_nonneg hη.le (Real.sqrt_nonneg _))
      _ ≤ K * (η * carrierInProof_13) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left   hs hη.le) hK0
      _ = K * η * carrierInProof_13 := by ring
      _ ≤ Real.sqrt η / 100 := b.mulLeSqrt_2
  have univPiFinset : C₃ * Real.sqrt (rr + 1) * o ≤ Real.sqrt η / 100 := by
    calc C₃ * Real.sqrt (rr + 1) * o = C₃ * (Real.sqrt (rr + 1) * o) := by ring
      _ ≤ K * (Real.sqrt (rr + 1) * o) := key _ (mul_nonneg hq0Impl hONonneg_2)
      _ = (K * Real.sqrt (rr + 1)) * o := by ring
      _ ≤ (K * Real.sqrt (rr + 1)) * T ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hOLePow (mul_nonneg hK0 hq0Impl)
      _ ≤ Real.sqrt η / 100 :=
          b.powLeSqrt_2 (mul_le_mul_of_nonneg_left (hq.trans (by linarith)) hK0)
  have ltOfLeOfNeSubAddCancel : C₃ * T⁻¹ ≤ Real.sqrt η / 100 := by
    calc C₃ * T⁻¹ ≤ K * T⁻¹ := key _ hT0Impl
      _ ≤ K * T ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left powLePowIffRightOfLtOne hK0
      _ ≤ Real.sqrt η / 100 := b.powLeSqrt_2 hKInclusion
  have hSqrtEqMulNonneg : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have hA : C₃ * (ε + 2 / T) + C₃ * e7Impl + C₃ * η * Real.sqrt (r * carrierInProof_13) + C₃ * Real.sqrt (rr + 1) * o + C₃ * T⁻¹ ≤
      C * ε + Real.sqrt η / 2 := by linarith only [t1, mapMulMulNeZeroEq, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel, hSqrtEqMulNonneg]
  have hMulEqMulNonneg_3 : T ≤ a * ρ := by
    rw [ha]
    have h1 := b.oneLeH
    linarith only [b.tLeH, h1, mul_le_mul_of_nonneg_left algebraMapInProof_148 (by linarith : (0 : ℝ) ≤ h)]
  have hMulEqLtOfLtOfLe_4 : 0 < a * ρ := lt_of_lt_of_le hT hMulEqMulNonneg_3
  have hinv : 1 / (a * ρ) ≤ T⁻¹ := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le hT hMulEqMulNonneg_3
  have hClosedBallMembership : 0 ≤ Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + e7Impl :=
    add_nonneg (add_nonneg (mul_nonneg hq0Impl (add_nonneg hONonneg_2 hT0Impl)) (one_div_nonneg.mpr hMulEqLtOfLtOfLe_4.le)) hValueNonneg_146
  have hB : C₃ * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + e7Impl) ≤ Real.sqrt η / 2 := by
    have s1 : K * (Real.sqrt (rr + 1) * (o + T⁻¹)) ≤ Real.sqrt η / 100 := by
      calc K * (Real.sqrt (rr + 1) * (o + T⁻¹)) ≤ K * (Real.sqrt (rr + 1) * (2 * T ^ (-(1 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hq0Impl) hK0
        _ = (2 * K * Real.sqrt (rr + 1)) * T ^ (-(1 / 2 : ℝ)) := by ring
        _ ≤ Real.sqrt η / 100 := b.powLeSqrt_2 (by
            linarith only [mul_le_mul_of_nonneg_left (show 2 * Real.sqrt (rr + 1) ≤ Θ ^ 2 by linarith only [hq, hTBound_3]) hK0])
    have s2 : K * (1 / (a * ρ)) ≤ Real.sqrt η / 100 :=
      (mul_le_mul_of_nonneg_left hinv hK0).trans
        ((mul_le_mul_of_nonneg_left powLePowIffRightOfLtOne hK0).trans (b.powLeSqrt_2 hKInclusion))
    have s3Impl : K * e7Impl ≤ Real.sqrt η / 100 := b.mulLeSqrt h9Impl hValueNonneg_56 hValueNonneg_146
    calc C₃ * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + e7Impl)
        ≤ K * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + e7Impl) := key _ hClosedBallMembership
      _ = K * (Real.sqrt (rr + 1) * (o + T⁻¹)) + K * (1 / (a * ρ)) + K * e7Impl := by ring
      _ ≤ Real.sqrt η / 2 := by linarith only [s1, s2, s3Impl, hSqrtEqMulNonneg]
  have hm0 : 0 ≤ m := by linarith
  calc _ ≤ (C * ε + Real.sqrt η / 2) * m + Real.sqrt η / 2 * m :=
        add_le_add (mul_le_mul_of_nonneg_right hA hm0)
          (hB.trans (le_mul_of_one_le_right (by linarith) hm))
    _ = (C * ε + Real.sqrt η) * m := by ring

theorem powBoundInProof_665 {τ : ℝ} {E : ℕ} (hτ : h⁻¹ ≤ τ) (hlo : 3 * (n : ℝ) * Real.log Y ≤ E * Real.log 2) :
    10 * Y ^ n * T ≤ τ * (2 : ℝ) ^ E := by
  have hh := b.oneLeH
  have listHeightLog : 0 < h := by linarith
  have hT := b.tEqLeSelfPowLe
  have hhT := b.mulPos_4
  have hY0Impl : 0 < Y := lt_of_lt_of_le hhT b.hMulLeY
  have h10Impl : (10 : ℝ) ≤ h * T := by nlinarith
  have hLLeY := b.logBound_284
  have hl1Impl : 1 ≤ Real.log (h * T) := b.oneLeLog_17.trans b.logBound_22
  have hLogEqLogLeLog_50 : Real.log 10 ≤ Real.log (h * T) := Real.log_le_log (by norm_num) h10Impl
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast b.hNBound
  have h2n : 2 * Real.log Y ≤ n * Real.log Y := mul_le_mul_of_nonneg_right hn2 (by linarith)
  have hP0 : 0 < 10 * (h * T) * Y ^ n := by positivity
  have hP : 10 * (h * T) * Y ^ n ≤ (2 : ℝ) ^ E := by
    rw [← Real.log_le_log_iff hP0 (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hhT.ne', Real.log_pow, Real.log_pow]
    linarith only [hlo, h2n, hLogEqLogLeLog_50, hLLeY, hl1Impl]
  have e : 10 * Y ^ n * T = (10 * (h * T) * Y ^ n) * h⁻¹ := by
    rw [show 10 * (h * T) * Y ^ n * h⁻¹ = 10 * Y ^ n * T * (h * h⁻¹) by ring, mul_inv_cancel₀ listHeightLog.ne', mul_one]
  rw [e, mul_comm τ]
  exact mul_le_mul hP hτ (inv_nonneg.mpr listHeightLog.le) (by positivity)

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.BaseSqrtLeLeftTheory.Base
