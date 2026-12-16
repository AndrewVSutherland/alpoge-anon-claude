module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.DivInvEqMulLogDivTheory

theorem logLePow_51 {a G r ρ : ℝ} (ha : 10 ^ 5 ≤ a) (hG : a ^ 1000 ≤ G) (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hra : r + ρ ≤ a) :
    a ^ 10 * G + 20 * (r + ρ + 1) * a * (1 + Real.log (a / (2 * a ^ 10 * G)⁻¹)) + r + 1 ≤ 2 * a ^ 10 * G := by
  have ha1Impl : 1 ≤ a := le_trans (by norm_num) ha
  have ha0 : 0 < a := by linarith
  have hpowImpl : a ≤ a ^ 1000 := le_self_pow₀ ha1Impl (by norm_num)
  have hG1Impl : 1 ≤ G := le_trans (le_trans ha1Impl hpowImpl) hG
  have hG0Impl : 0 < G := by linarith
  have memComplSingletonIff : (0 : ℝ) < a ^ 20 := by positivity
  have differentiableOnEqExp : Real.log (a / (2 * a ^ 10 * G)⁻¹) = Real.log 2 + 11 * Real.log a + Real.log G := by
    rw [div_inv_eq_mul]
    have e : a * (2 * a ^ 10 * G) = 2 * a ^ 11 * G := by ring
    rw [e, Real.log_mul (by positivity) hG0Impl.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    ring
  have hl2Impl : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hla : Real.log a ≤ a := (Real.log_le_sub_one_of_pos ha0).trans (by linarith)
  have hLamNeZero : 0 ≤ Real.log a := Real.log_nonneg ha1Impl
  have hPowLeG_3 : Real.log G ≤ G / a ^ 20 + 20 * a := by
    have e : Real.log G = Real.log (G / a ^ 20) + 20 * Real.log a := by
      rw [Real.log_div hG0Impl.ne' memComplSingletonIff.ne', Real.log_pow]
      push_cast
      ring
    have h1 := Real.log_le_sub_one_of_pos (div_pos hG0Impl memComplSingletonIff)
    rw [e]
    linarith
  have hLogEqLogNonneg_44 : 0 ≤ Real.log G := Real.log_nonneg hG1Impl
  set L := 1 + Real.log (a / (2 * a ^ 10 * G)⁻¹) with hL
  have hL0Impl : 0 ≤ L := by
    rw [hL, differentiableOnEqExp]
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have hLbImpl : L ≤ 2 + 31 * a + G / a ^ 20 := by
    rw [hL, differentiableOnEqExp]
    linarith
  have hK : 20 * (r + ρ + 1) * a ≤ 40 * a ^ 2 := by nlinarith
  have s1 : 20 * (r + ρ + 1) * a * L ≤ 40 * a ^ 2 * L := mul_le_mul_of_nonneg_right hK hL0Impl
  have s2 : 40 * a ^ 2 * L ≤ 40 * a ^ 2 * (2 + 31 * a + G / a ^ 20) :=
    mul_le_mul_of_nonneg_left hLbImpl (by positivity)
  have s3Impl : 40 * a ^ 2 * (G / a ^ 20) ≤ G := by
    have e : 40 * a ^ 2 * (G / a ^ 20) = (40 / a ^ 18) * G := by
      field_simp
    rw [e]
    have memComplSingletonIff_4 : 40 ≤ a ^ 18 := le_trans (by linarith) (le_self_pow₀ ha1Impl (by norm_num))
    have hq : 40 / a ^ 18 ≤ 1 := (div_le_one (by positivity)).2 memComplSingletonIff_4
    exact mul_le_of_le_one_left hG0Impl.le hq
  have s4Impl : 40 * a ^ 2 * (2 + 31 * a) + a + 1 ≤ a ^ 4 := by
    have h3 : 0 ≤ a ^ 3 := by positivity
    have e4 : a ^ 4 = a * a ^ 3 := by ring
    have ha3Impl : a ≤ a ^ 3 := le_self_pow₀ ha1Impl (by norm_num)
    have ha2Impl : a ^ 2 ≤ a ^ 3 := pow_le_pow_right₀ ha1Impl (by norm_num)
    have hPowEqMulLeMulOfNonnegRight_21 : 1322 * a ^ 3 ≤ a * a ^ 3 := mul_le_mul_of_nonneg_right (by linarith) h3
    nlinarith
  have cardGt : a ^ 4 ≤ G := le_trans (pow_le_pow_right₀ ha1Impl (by norm_num)) hG
  have synthInstanceCheckSynthOrder : 2 * G ≤ a ^ 10 * G := by
    have : (2 : ℝ) ≤ a ^ 10 := le_trans (by linarith) (le_self_pow₀ ha1Impl (by norm_num))
    exact mul_le_mul_of_nonneg_right this hG0Impl.le
  have e2 : 40 * a ^ 2 * (2 + 31 * a + G / a ^ 20) = 40 * a ^ 2 * (2 + 31 * a) + 40 * a ^ 2 * (G / a ^ 20) := by
    ring
  linarith

end ArtinLSeries.ShiftedCoefficientFamilies.DivInvEqMulLogDivTheory
