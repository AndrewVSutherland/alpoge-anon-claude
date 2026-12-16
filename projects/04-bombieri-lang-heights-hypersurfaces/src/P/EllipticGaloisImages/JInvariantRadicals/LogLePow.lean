module
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.RealCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

theorem logLePow_32 {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    log x ^ m ≤ (8 * m) ^ m * x ^ (1 / 8 : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 8)
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hLogIdentity_55 : (0 : ℝ) < 8 * m := by positivity
    set t := log x / (8 * m) with ht
    have ht0Impl : 0 ≤ t := div_nonneg (Real.log_nonneg hx) hLogIdentity_55.le
    have hte : t ≤ exp t := by linarith [Real.add_one_le_exp t]
    have differentiableOnEqExp : log x = 8 * m * t := by rw [ht]; field_simp
    have hpowImpl : t ^ m ≤ exp t ^ m := pow_le_pow_left₀ ht0Impl hte m
    have hexpImpl : exp t ^ m = x ^ (1 / 8 : ℝ) := by
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by linarith), differentiableOnEqExp]
      congr 1
      ring
    rw [differentiableOnEqExp, mul_pow, ← hexpImpl]
    exact mul_le_mul_of_nonneg_left hpowImpl (by positivity)

end Corollaries
