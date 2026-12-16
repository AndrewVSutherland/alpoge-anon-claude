module

public import Mathlib

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.NodeSumRangeReflectTheory

theorem logLeMax (RangeStepCondition_2 : ℝ) {k intermediateFieldFrame a H : ℕ} (hk : 1 ≤ k) (hR0Impl : 1 ≤ intermediateFieldFrame) (ha : 1 ≤ a) (hH : 1 ≤ H) {SL : ℝ}
    (hSLImpl : SL ≤ k * (k * Real.log (2 * H))) :
    (k * (2 * intermediateFieldFrame : ℕ) ^ 2 * Real.log 4 + RangeStepCondition_2 * (k * (2 * intermediateFieldFrame) : ℕ) * Real.log (2 * (k * (2 * intermediateFieldFrame) : ℕ))) +
        Real.log a * (k * intermediateFieldFrame) + 2 * (2 * intermediateFieldFrame : ℕ) * SL +
        2 * Real.log (Real.exp 1 * k) * ((2 * intermediateFieldFrame : ℕ) * ((k * (2 * intermediateFieldFrame)) : ℕ)) ≤
      (max RangeStepCondition_2 0 + 5) * k * (2 * intermediateFieldFrame : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
        (max RangeStepCondition_2 0 + 5) * k ^ 2 * (2 * intermediateFieldFrame : ℕ) * Real.log (2 * a * H * k * (2 * intermediateFieldFrame : ℕ)) := by
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0Impl : (0 : ℝ) < k := by linarith
  have hR2Impl : (2 : ℝ) ≤ ((2 * intermediateFieldFrame : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * intermediateFieldFrame)
  have hMulIdentity_512 : (intermediateFieldFrame : ℝ) ≤ ((2 * intermediateFieldFrame : ℕ) : ℝ) := by exact_mod_cast (by omega : intermediateFieldFrame ≤ 2 * intermediateFieldFrame)
  have hOneLeMulOfOneLeOfOneLe_5 : (0 : ℝ) ≤ intermediateFieldFrame := by positivity
  have hNBound_4 : (((k * (2 * intermediateFieldFrame)) : ℕ) : ℝ) = k * ((2 * intermediateFieldFrame : ℕ) : ℝ) := by push_cast; ring
  have ha1Impl : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have expInProof_149 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set R : ℝ := ((2 * intermediateFieldFrame : ℕ) : ℝ) with hR
  set L1 := Real.log (Real.exp 1 * k) with logExp_11
  set L2 := Real.log (2 * a * H * k * R) with hZmultiples_6
  have hValueEqZero_15 : (1 : ℝ) ≤ k * R := one_le_mul_of_one_le_of_one_le hk1Impl (by linarith)
  have hMulEqOneLeMulOfOneLeOfOneLe_23 : (1 : ℝ) ≤ H * (k * R) := one_le_mul_of_one_le_of_one_le expInProof_149 hValueEqZero_15
  have hbig : 2 * a * H * k * R = 2 * a * (H * (k * R)) := by ring
  have hLogEqLogLeLog_15 : Real.log a ≤ L2 := Real.log_le_log (by linarith) (by rw [hbig]; nlinarith)
  have hLogEqBy_232 : Real.log (2 * H) ≤ L2 := by
    refine Real.log_le_log (by linarith) ?_
    have : 2 * a * H * k * R = (2 * H) * (a * (k * R)) := by ring
    rw [this]
    have h1 : (1 : ℝ) ≤ a * (k * R) := one_le_mul_of_one_le_of_one_le ha1Impl hValueEqZero_15
    nlinarith
  have hLogEqBy_327 : Real.log (2 * (k * R)) ≤ L2 := by
    refine Real.log_le_log (by linarith) ?_
    have : 2 * a * H * k * R = (2 * (k * R)) * (a * H) := by ring
    rw [this]
    have h1 : (1 : ℝ) ≤ a * H := one_le_mul_of_one_le_of_one_le ha1Impl expInProof_149
    nlinarith
  have hLogEqLogNonneg_35 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hL2 : 0 ≤ L2 := hLogEqLogNonneg_35.trans hLogEqBy_232
  have hGLeLamIdentity : 0 ≤ Real.log (2 * (k * R)) := Real.log_nonneg (by linarith)
  have hL1Impl : 1 ≤ L1 := by
    rw [logExp_11, Real.log_mul (Real.exp_pos 1).ne' hk0Impl.ne', Real.log_exp]
    linarith [Real.log_nonneg hk1Impl]
  have hLogEqBy_4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  rw [hNBound_4]
  have e2 : 2 * L1 * (R * (k * R)) = 2 * (k * R ^ 2 * L1) := by ring
  rw [e2]
  have g1 : k * R ^ 2 * Real.log 4 ≤ 3 * (k * R ^ 2 * L1) := by
    have := mul_le_mul_of_nonneg_left (hLogEqBy_4.trans (by linarith : (3 : ℝ) ≤ 3 * L1))
      (by positivity : (0 : ℝ) ≤ k * R ^ 2)
    linarith
  have hkkImpl : (k : ℝ) * R ≤ k ^ 2 * R := by
    have h : (k : ℝ) ≤ k ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_right hk0Impl.le hk1Impl
    exact mul_le_mul_of_nonneg_right h (by linarith)
  have hx0 : 0 ≤ k * R * Real.log (2 * (k * R)) := mul_nonneg (by positivity) hGLeLamIdentity
  have hx1 : k * R * Real.log (2 * (k * R)) ≤ k ^ 2 * R * L2 := by
    have h1 := mul_le_mul_of_nonneg_left hLogEqBy_327 (by positivity : (0 : ℝ) ≤ k * R)
    have h2 := mul_le_mul_of_nonneg_right hkkImpl hL2
    linarith
  have g2 : RangeStepCondition_2 * (k * R) * Real.log (2 * (k * R)) ≤ max RangeStepCondition_2 0 * (k ^ 2 * R * L2) := by
    have h3 := mul_le_mul_of_nonneg_right (le_max_left RangeStepCondition_2 0) hx0
    have h4 := mul_le_mul_of_nonneg_left hx1 (le_max_right RangeStepCondition_2 0)
    linarith
  have continuousLinearMapInProof : Real.log a * (k * intermediateFieldFrame) ≤ k ^ 2 * R * L2 := by
    have h1 : (k : ℝ) * intermediateFieldFrame ≤ k ^ 2 * R := (mul_le_mul_of_nonneg_left hMulIdentity_512 hk0Impl.le).trans hkkImpl
    have := mul_le_mul hLogEqLogLeLog_15 h1 (by positivity) hL2
    linarith
  have subgroupInProof_2 : 2 * R * SL ≤ 2 * (k ^ 2 * R * L2) := by
    have h1 : SL ≤ k ^ 2 * L2 := by
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogEqBy_232 hk0Impl.le) hk0Impl.le
      have e : (k : ℝ) * (k * L2) = k ^ 2 * L2 := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * R)
    linarith
  have decayLog : 0 ≤ max RangeStepCondition_2 0 * (k * R ^ 2 * L1) := mul_nonneg (le_max_right _ _) (by positivity)
  have liftExistsNatGe : 0 ≤ k ^ 2 * R * L2 := mul_nonneg (by positivity) hL2
  linarith

end ArtinLSeries.NodeInterpolation.NodeSumRangeReflectTheory
