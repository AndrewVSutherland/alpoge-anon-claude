module

public import Mathlib

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.SExpBoundDivOneSubOfIntervalTheory

theorem powLeSqrt_3 {T Θ o N₃ N₄ : ℝ} (hT : 100 ≤ T) (hΘ : 100 ≤ Θ) (hPowBound_3 : Θ ^ 602000 ≤ T) (ho : 0 ≤ o)
    (ho' : o ≤ T ^ (-(3 / 5 : ℝ))) (hN₃ : 1 ≤ N₃) (hPowBound_135 : N₃ ≤ Θ ^ 301) (hOneBound_54 : 1 ≤ N₄) :
    Θ ^ 3 * o + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧ N₃ ≤ T ^ (1 / 2000 : ℝ) ∧
      Real.sqrt N₃ * (Θ ^ 3 * o + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
      Real.sqrt N₄ * (Real.sqrt N₃ * (Θ ^ 3 * o + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ))) +
          T ^ (-(9 / 10 : ℝ)) ≤ Θ ^ 100 * Real.sqrt (N₃ * N₄) * (o + T ^ (-(9 / 10 : ℝ))) := by
  have hT0Impl : 0 < T := by linarith
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  set u : ℝ := T ^ (-(1 / 10 : ℝ)) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hT0Impl _
  have hu1 : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hpowImpl : ∀ k : ℕ, T ^ (-((k : ℝ) / 10)) = u ^ k := by
    intro k
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    congr 1
    ring
  have h5 : T ^ (-(1 / 2 : ℝ)) = u ^ 5 := by rw [← hpowImpl 5]; norm_num
  have h6Impl : T ^ (-(3 / 5 : ℝ)) = u ^ 6 := by rw [← hpowImpl 6]; norm_num
  have h9Impl : T ^ (-(9 / 10 : ℝ)) = u ^ 9 := by rw [← hpowImpl 9]; norm_num
  have h10Impl : u ^ 10 * T = 1 := by
    rw [← hpowImpl 10]
    have e : (-(((10 : ℕ) : ℝ) / 10)) = -1 := by norm_num
    rw [e, Real.rpow_neg_one, inv_mul_cancel₀ hT0Impl.ne']
  set a : ℝ := Θ ^ 154 * u with mvPowerSeriesSlice
  have ha0 : 0 ≤ a := by positivity
  have ha : a ≤ 1 / 4 := by
    have hb : Θ ^ 1540 * 4 ^ 10 ≤ T := by
      calc Θ ^ 1540 * 4 ^ 10 ≤ Θ ^ 1540 * Θ ^ 10 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (by norm_num) (by linarith) 10
        _ = Θ ^ 1550 := by ring
        _ ≤ Θ ^ 602000 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
        _ ≤ T := hPowBound_3
    have e : a ^ 10 * T = Θ ^ 1540 * (u ^ 10 * T) := by rw [mvPowerSeriesSlice]; ring
    rw [h10Impl, mul_one] at e
    have h1 : (a ^ 10 * 4 ^ 10) * T ≤ 1 * T := by
      have : (a ^ 10 * 4 ^ 10) * T = (a ^ 10 * T) * 4 ^ 10 := by ring
      rw [this, e]
      linarith
    have h2 : a ^ 10 * 4 ^ 10 ≤ 1 := le_of_mul_le_mul_right h1 hT0Impl
    have h3 : a ^ 10 ≤ (1 / 4) ^ 10 := by
      have : ((1 : ℝ) / 4) ^ 10 = 1 / 4 ^ 10 := by norm_num
      rw [this, le_div_iff₀ (by positivity)]
      exact h2
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h3
  have hPowIdentity_10 : u ^ 4 ≤ u := pow_le_of_le_one hu0.le hu1 (by norm_num)
  have hMulLeU : u ≤ a := by
    rw [mvPowerSeriesSlice]
    exact le_mul_of_one_le_left hu0.le (one_le_pow₀ hOneStrictBound_2)
  have hPowEqLeTrans : Θ ^ 3 * u ≤ a := by
    rw [mvPowerSeriesSlice]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)) hu0.le
  have hPowEqBy_539 : Θ ^ 151 * u ^ 4 ≤ a := by
    rw [mvPowerSeriesSlice]
    exact mul_le_mul (pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)) hPowIdentity_10 (by positivity) (by positivity)
  rw [h6Impl] at ho'
  rw [h5, h9Impl]
  have hPowEqLeSelfPow_12 : 0 ≤ u ^ 5 := by positivity
  have p1 : Θ ^ 3 * o ≤ Θ ^ 3 * u ^ 6 := mul_le_mul_of_nonneg_left ho' (by positivity)
  have q1Impl : Θ ^ 3 * u ^ 6 ≤ (1 / 4) * u ^ 5 := by
    have : Θ ^ 3 * u ^ 6 = (Θ ^ 3 * u) * u ^ 5 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (hPowEqLeTrans.trans ha) hPowEqLeSelfPow_12
  have q2Impl : u ^ 9 ≤ (1 / 4) * u ^ 5 := by
    have : u ^ 9 = u ^ 4 * u ^ 5 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right ((hPowIdentity_10.trans hMulLeU).trans ha) hPowEqLeSelfPow_12
  have hEquivIdentity : Real.sqrt N₃ ≤ Θ ^ 151 := by
    have h := Real.sqrt_le_sqrt (show N₃ ≤ (Θ ^ 151) ^ 2 by
      calc N₃ ≤ Θ ^ 301 := hPowBound_135
        _ ≤ Θ ^ 302 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
        _ = (Θ ^ 151) ^ 2 := by ring)
    rwa [Real.sqrt_sq (by positivity)] at h
  have hONonneg_2 : 0 ≤ Θ ^ 3 * o + u ^ 9 := by positivity
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ Θ ^ 602000) hPowBound_3 (by norm_num : (0 : ℝ) ≤ 1 / 2000)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      show ((602000 : ℕ) : ℝ) * (1 / 2000) = ((301 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    linarith
  · have r1 : Real.sqrt N₃ * (Θ ^ 3 * o + u ^ 9) ≤ Θ ^ 151 * (Θ ^ 3 * u ^ 6 + u ^ 9) :=
      mul_le_mul hEquivIdentity (by linarith) hONonneg_2 (by positivity)
    have r2 : Θ ^ 151 * (Θ ^ 3 * u ^ 6 + u ^ 9) = (Θ ^ 154 * u) * u ^ 5 + (Θ ^ 151 * u ^ 4) * u ^ 5 := by ring
    have addBound : (Θ ^ 154 * u) * u ^ 5 ≤ (1 / 4) * u ^ 5 := mul_le_mul_of_nonneg_right ha hPowEqLeSelfPow_12
    have zMod_4 : (Θ ^ 151 * u ^ 4) * u ^ 5 ≤ (1 / 4) * u ^ 5 := mul_le_mul_of_nonneg_right (hPowEqBy_539.trans ha) hPowEqLeSelfPow_12
    linarith
  · set b : ℝ := u ^ 9 with hcposInProof_3
    have hb : 0 ≤ b := by positivity
    have h3 : 1 ≤ Real.sqrt N₃ := Real.one_le_sqrt.mpr hN₃
    have h4 : 1 ≤ Real.sqrt N₄ := Real.one_le_sqrt.mpr hOneBound_54
    rw [Real.sqrt_mul (by linarith : (0 : ℝ) ≤ N₃)]
    set powBoundInProof_2 := Real.sqrt N₃
    set powBoundInProof_8 := Real.sqrt N₄
    have hP : 1 ≤ powBoundInProof_2 * powBoundInProof_8 := one_le_mul_of_one_le_of_one_le h3 h4
    have hPowLeX_3 : powBoundInProof_8 ≤ powBoundInProof_2 * powBoundInProof_8 := le_mul_of_one_le_left (by linarith) h3
    have hLe_50 : Θ ^ 3 ≤ Θ ^ 100 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
    have hPowEqLeTrans_82 : (3 : ℝ) ≤ Θ ^ 100 := le_trans (by linarith) (le_self_pow₀ hOneStrictBound_2 (by norm_num))
    have s1 : (powBoundInProof_2 * powBoundInProof_8) * (Θ ^ 3 * o) ≤ (powBoundInProof_2 * powBoundInProof_8) * (Θ ^ 100 * o) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLe_50 ho) (by positivity)
    have s2 : powBoundInProof_8 * b ≤ (powBoundInProof_2 * powBoundInProof_8) * b := mul_le_mul_of_nonneg_right hPowLeX_3 hb
    have s3Impl : b ≤ (powBoundInProof_2 * powBoundInProof_8) * b := le_mul_of_one_le_left hb hP
    have s4Impl : 3 * ((powBoundInProof_2 * powBoundInProof_8) * b) ≤ Θ ^ 100 * ((powBoundInProof_2 * powBoundInProof_8) * b) := mul_le_mul_of_nonneg_right hPowEqLeTrans_82 (by positivity)
    have e1 : powBoundInProof_8 * (powBoundInProof_2 * (Θ ^ 3 * o + b) + b) + b = (powBoundInProof_2 * powBoundInProof_8) * (Θ ^ 3 * o) + (powBoundInProof_2 * powBoundInProof_8) * b + powBoundInProof_8 * b + b := by ring
    have e2 : Θ ^ 100 * (powBoundInProof_2 * powBoundInProof_8) * (o + b) = (powBoundInProof_2 * powBoundInProof_8) * (Θ ^ 100 * o) + Θ ^ 100 * ((powBoundInProof_2 * powBoundInProof_8) * b) := by ring
    rw [e1, e2]
    linarith

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.SExpBoundDivOneSubOfIntervalTheory
