module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl

namespace PowLePowIffLeftRpowNonnegTheory

theorem powLeS_7 {S x : ℝ} (hS : 100 ≤ S) (hx : 1 ≤ x) (hPowLeS_5 : x ^ 10 ≤ S) :
    x * (2 * S ^ (1 / 4 : ℝ)) ≤ S := by
  have hS0 : 0 ≤ S := by linarith
  set t := S ^ (1 / 4 : ℝ) with ht
  have ht0Impl : 0 ≤ t := Real.rpow_nonneg hS0 _
  have h4 : t ^ 4 = S := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hS0]
    norm_num
  have hPowLeX_3 : x ^ 4 ≤ t ^ 4 := by
    rw [h4]
    exact le_trans (pow_le_pow_right₀ hx (by norm_num)) hPowLeS_5
  have hxt : x ≤ t := (pow_le_pow_iff_left₀ (by linarith) ht0Impl (by norm_num)).1 hPowLeX_3
  have ht2Impl : 10 ≤ t ^ 2 := by nlinarith [sq_nonneg (t ^ 2)]
  nlinarith [mul_le_mul_of_nonneg_left hxt ht0Impl]

theorem mulLePow_43 {S P b d x : ℝ} (hS : 1 ≤ S) (hP : 0 < P) (hb : 8 * P * S ^ 21 ≤ b) (hd0Impl : 0 ≤ d)
    (hd : d ≤ S) (hx0 : 0 ≤ x) (hx : x ≤ 8 * P) : d * x / b ≤ S⁻¹ ^ 20 := by
  have hS0 : 0 < S := by linarith
  have hb0Impl : 0 < b := lt_of_lt_of_le (by positivity) hb
  rw [div_le_iff₀ hb0Impl, inv_pow]
  have h1 : (S ^ 20)⁻¹ * (8 * P * S ^ 21) = 8 * P * S := by
    field_simp
  have h2 : (S ^ 20)⁻¹ * (8 * P * S ^ 21) ≤ (S ^ 20)⁻¹ * b :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have h3 : d * x ≤ S * (8 * P) := mul_le_mul hd hx hx0 (by linarith)
  nlinarith

end PowLePowIffLeftRpowNonnegTheory

end ZeroFreeHalfPlane.Field.QuantitativeImpl
