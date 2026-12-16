module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Corollaries.LargeModPImage

open Real

theorem powLtLog {p A d : ℝ} (hd : 1 ≤ d) (hA : 10 ^ 30 * d ^ 7 ≤ A) (hp : A ^ 600 < p) :
    (10 : ℝ) ^ 18000 < p ∧ 1 ≤ log p ∧ log p ≤ 1200 * p ^ (1 / 1200 : ℝ) ∧
      10 ^ 40 * A ^ 2 * log p ^ 4 ≤ p ^ (1 / 4 : ℝ) := by
  have hPowEqLeTrans_50 : (10 : ℝ) ^ 30 ≤ A :=
    le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hd)) hA
  have hA0Impl : 0 ≤ A := le_trans (by positivity) hPowEqLeTrans_50
  have hbig : (10 : ℝ) ^ 18000 < p := by
    have h : ((10 : ℝ) ^ 30) ^ 600 ≤ A ^ 600 := pow_le_pow_left₀ (by positivity) hPowEqLeTrans_50 600
    rw [← pow_mul] at h
    exact lt_of_le_of_lt h hp
  have hp0 : 0 < p := lt_trans (by positivity) hbig
  have logInProof_152 : 1 ≤ log p := by
    have h10Impl : 1 - (10 : ℝ)⁻¹ ≤ log 10 := one_sub_inv_le_log_of_pos (by norm_num)
    have hlt : log ((10 : ℝ) ^ 18000) < log p := log_lt_log (by positivity) hbig
    rw [log_pow] at hlt
    norm_num at h10Impl hlt
    linarith
  have logInProof_150 : log p ≤ 1200 * p ^ (1 / 1200 : ℝ) := by
    calc log p ≤ p ^ (1 / 1200 : ℝ) / (1 / 1200) := log_le_rpow_div hp0.le (by norm_num)
      _ = 1200 * p ^ (1 / 1200 : ℝ) := by ring
  refine ⟨hbig, logInProof_152, logInProof_150, ?_⟩
  set q := p ^ (1 / 1200 : ℝ) with rangePolynomial_2
  have hq0Impl : 0 ≤ q := rpow_nonneg hp0.le _
  have hqp : q ^ 1200 = p := by
    rw [rangePolynomial_2, ← rpow_natCast, ← rpow_mul hp0.le]
    norm_num
  have hq4 : p ^ (1 / 4 : ℝ) = q ^ 300 := by
    rw [rangePolynomial_2, ← rpow_natCast, ← rpow_mul hp0.le]
    norm_num
  have hMapDivIdentity_2 : (10 : ℝ) ≤ q := by
    have h : ((10 : ℝ) ^ 15) ^ 1200 < q ^ 1200 := by
      rw [hqp, ← pow_mul]
      exact hbig
    exact le_trans (le_self_pow₀ (by norm_num) (by norm_num))
      (lt_of_pow_lt_pow_left₀ 1200 hq0Impl h).le
  have hALeAdd : A ^ 2 ≤ q ^ 4 := by
    have h : A ^ 600 < (q ^ 2) ^ 600 := by
      rw [← pow_mul, hqp]
      exact hp
    have h2 : A < q ^ 2 := lt_of_pow_lt_pow_left₀ 600 (by positivity) h
    calc A ^ 2 ≤ (q ^ 2) ^ 2 := pow_le_pow_left₀ hA0Impl h2.le 2
      _ = q ^ 4 := by ring
  have hL : log p ^ 4 ≤ 1200 ^ 4 * q ^ 4 := by
    calc log p ^ 4 ≤ (1200 * q) ^ 4 := pow_le_pow_left₀ (by linarith) logInProof_150 4
      _ = 1200 ^ 4 * q ^ 4 := by ring
  have hq1Impl : (1 : ℝ) ≤ q := le_trans (by norm_num) hMapDivIdentity_2
  have hc : (10 : ℝ) ^ 40 * 1200 ^ 4 ≤ q ^ 292 :=
    calc (10 : ℝ) ^ 40 * 1200 ^ 4 ≤ 10 ^ 56 := by norm_num
      _ ≤ q ^ 56 := pow_le_pow_left₀ (by norm_num) hMapDivIdentity_2 56
      _ ≤ q ^ 292 := pow_le_pow_right₀ hq1Impl (by norm_num)
  rw [hq4]
  calc 10 ^ 40 * A ^ 2 * log p ^ 4 ≤ 10 ^ 40 * q ^ 4 * (1200 ^ 4 * q ^ 4) := by
        gcongr
    _ = (10 ^ 40 * 1200 ^ 4) * q ^ 8 := by ring
    _ ≤ q ^ 292 * q ^ 8 := by gcongr
    _ = q ^ 300 := by ring

end Corollaries.LargeModPImage
