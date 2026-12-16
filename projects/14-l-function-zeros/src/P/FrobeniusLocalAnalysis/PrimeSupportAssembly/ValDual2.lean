module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace ArtinLSeries.MulSelfSqrtDivEqDivIffTheory

theorem powLeOne_8 {x : ℝ} (hx : 1 ≤ x) {k m : ℕ} (injRingHom : k ≤ m) : x ^ k * (x ^ m)⁻¹ ≤ 1 := by
  have hm : 0 < x ^ m := pow_pos (by linarith) m
  rw [← div_eq_mul_inv, div_le_one hm]
  exact pow_le_pow_right₀ hx injRingHom

theorem valDual {S D logSqrt_2 G h x I a₀ μ inrInl SubringEtaleLamEtaleRegData c₁ c₂ c₃ c₄ : ℝ} (hh : 1 ≤ h) (hI : 1 ≤ I) (hQ : 0 ≤ logSqrt_2)
    (hx : (99 + 18 * logSqrt_2) ^ 2 ≤ x) (ha₀ : a₀ = h * x) (hμ : μ ≤ h)
    (prodMulDistribHprod : inrInl + SubringEtaleLamEtaleRegData ≤ D + I * h + h / x + h / x + 2 * μ) (hc : S - c₁ - c₃ ≤ inrInl)
    (hq : logSqrt_2 * (G - c₂) - c₄ ≤ SubringEtaleLamEtaleRegData) (h₁ : c₁ ≤ 6 * I * h) (h₂ : c₂ ≤ 6 * I * h)
    (h₃₄ : c₃ + c₄ ≤ 22 * I * h) :
    S ≤ D - logSqrt_2 * G + I * a₀ / (3 * Real.sqrt x) := by
  have hPowEqLeTrans_5 : 0 < 99 + 18 * logSqrt_2 := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hx1 : 1 ≤ x := le_trans (by nlinarith) hx
  have hs : 99 + 18 * logSqrt_2 ≤ Real.sqrt x := by
    have := Real.sqrt_le_sqrt hx
    rwa [Real.sqrt_sq hPowEqLeTrans_5.le] at this
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have he : I * a₀ / (3 * Real.sqrt x) = I * h * Real.sqrt x / 3 := by
    rw [ha₀, div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (-3 * I * h) * hsq
  have hhx : h / x ≤ h := div_le_self (by linarith) hx1
  have hCardEqPowMem : h ≤ I * h := by nlinarith
  have hCardNePowNeZero : 0 ≤ I * h := by positivity
  have hq2Impl : logSqrt_2 * c₂ ≤ logSqrt_2 * (6 * I * h) := mul_le_mul_of_nonneg_left h₂ hQ
  have key : I * h * (33 + 6 * logSqrt_2) ≤ I * h * Real.sqrt x / 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hs hCardNePowNeZero]
  rw [he]
  linarith

end ArtinLSeries.MulSelfSqrtDivEqDivIffTheory
