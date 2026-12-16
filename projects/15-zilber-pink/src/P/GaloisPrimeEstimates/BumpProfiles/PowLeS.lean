module
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.LogSqrtRpowNegOneTheory

theorem sqrtLePow {S L : ℝ} (hS : 100 ≤ S) (hL : 2 ≤ L) (differentiableOnEqExp : Real.log S ≤ L) :
    20 * Real.sqrt L * Real.sqrt (1 + Real.log (Real.sqrt L * S)) + 2 ≤ 100 * L ^ 2 := by
  have hL0Impl : 0 < L := by linarith
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0Impl
  have hLogIdentity_11 : Real.log L ≤ L := by
    have := Real.log_le_sub_one_of_pos hL0Impl
    linarith
  have h1 : Real.log (Real.sqrt L * S) ≤ L / 2 + L := by
    rw [Real.log_mul hsL.ne' (by linarith), Real.log_sqrt hL0Impl.le]
    linarith
  have h2 : 1 + Real.log (Real.sqrt L * S) ≤ 2 * L := by linarith
  have h3 : Real.sqrt (1 + Real.log (Real.sqrt L * S)) ≤ Real.sqrt (2 * L) := Real.sqrt_le_sqrt h2
  have h4 : Real.sqrt L * Real.sqrt (2 * L) = Real.sqrt 2 * L := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (Real.sqrt 2), ← mul_assoc,
      Real.mul_self_sqrt hL0Impl.le]
    ring
  have h5 : Real.sqrt 2 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  calc 20 * Real.sqrt L * Real.sqrt (1 + Real.log (Real.sqrt L * S)) + 2
      ≤ 20 * Real.sqrt L * Real.sqrt (2 * L) + 2 := by gcongr
    _ = 20 * (Real.sqrt 2 * L) + 2 := by rw [mul_assoc, h4]
    _ ≤ 20 * (2 * L) + 2 := by gcongr
    _ ≤ 100 * L ^ 2 := by nlinarith

theorem powBoundInProof_226 {S : ℝ} (hS : 1 ≤ S) : 1 / S ≤ S ^ (-(1 / 2) : ℝ) := by
  have hS0 : 0 < S := by linarith
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hS (by norm_num)

theorem powLeS {L S : ℝ} (hL : 1 ≤ L) {c : ℕ} (h : L ^ (c + 1) ≤ S) : L ^ c ≤ S :=
  le_trans (pow_le_pow_right₀ hL (Nat.le_succ c)) h

theorem addLePow_44 {S P b k : ℝ} (hS : 1 ≤ S) (hP : 0 < P) (hb : 8 * P * S ^ 21 ≤ b) (hk : k ≤ P) (hk0Impl : 0 ≤ k) :
    (6 * P + 2 * k) / b ≤ S⁻¹ ^ 20 := by
  have hS0 : 0 < S := by linarith
  have hb0Impl : 0 < b := lt_of_lt_of_le (by positivity) hb
  rw [div_le_iff₀ hb0Impl, inv_pow]
  have h1 : 6 * P + 2 * k ≤ 8 * P := by linarith
  have h2 : 8 * P ≤ (S ^ 20)⁻¹ * b := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hS (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 8 * P)]
  linarith

theorem powLeS_3 {S : ℝ} (hS : 16 ≤ S) : 2 * S ^ (1 / 4 : ℝ) ≤ S := by
  have hS0 : 0 ≤ S := by linarith
  set t := S ^ (1 / 4 : ℝ) with ht
  have ht0Impl : 0 ≤ t := Real.rpow_nonneg hS0 _
  have h4 : t ^ 4 = S := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hS0]
    norm_num
  have ht2Impl : 2 ≤ t := by
    by_contra h
    push_neg at h
    have : t ^ 4 < 2 ^ 4 := by gcongr
    linarith
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) ht2Impl 3]

end ZeroFreeHalfPlane.LogSqrtRpowNegOneTheory
