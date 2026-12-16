module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticExplicitInequalities2

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl

namespace LogCondition_23

theorem logIdentity_184 (r H A : ℕ) :
    Real.log (arithmeticExplicitInequalities_18 r H A) =
      (16 * r * (A + 1) : ℝ) * (Real.log 3 + Real.log (((r + 1) * (H + 1) : ℕ) : ℝ)) := by
  have hP : (((r + 1) * (H + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  have hcast : ((arithmeticExplicitInequalities_18 r H A : ℕ) : ℝ) =
      (3 * (((r + 1) * (H + 1) : ℕ) : ℝ)) ^ (16 * r * (A + 1)) := by
    simp only [arithmeticExplicitInequalities_18]
    push_cast
    ring
  rw [hcast, Real.log_pow, Real.log_mul (by norm_num) hP]
  push_cast
  ring

theorem oneLtLog_3 : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem logNonneg_96 (r H : ℕ) : 0 ≤ Real.log (((r + 1) * (H + 1) : ℕ) : ℝ) := by
  apply Real.log_nonneg
  have : (1 : ℕ) ≤ (r + 1) * (H + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact_mod_cast this

end LogCondition_23

open LogCondition_23 in
theorem logIdentityLogNonneg : LogCondition_23 := by
  intro r H A hr
  rw [logIdentity_184]
  have h3 := oneLtLog_3
  have hP := logNonneg_96 r H
  have h2 := Real.log_two_lt_d9
  have h2' := Real.log_two_gt_d9
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA : (0 : ℝ) ≤ A := by positivity
  set SubmoduleFinrankCondition := Real.log 3
  set SubMembershipMemPtsCondition := Real.log (((r + 1) * (H + 1) : ℕ) : ℝ)
  set L2 := Real.log 2
  constructor
  · nlinarith [mul_nonneg hA hP, mul_nonneg (mul_nonneg hA hP) (sub_nonneg.mpr hr'),
      mul_nonneg hA (sub_nonneg.mpr hr'), mul_le_mul_of_nonneg_left h3.le (mul_nonneg (by linarith : (0:ℝ) ≤ r) hA),
      mul_nonneg (mul_nonneg hA (by linarith : (0:ℝ) ≤ r)) (by linarith : (0:ℝ) ≤ 0.7 - L2),
      mul_pos (by linarith : (0:ℝ) < r) (by linarith : (0:ℝ) < SubmoduleFinrankCondition)]
  · nlinarith [mul_nonneg hP (sub_nonneg.mpr hr'), mul_nonneg (mul_nonneg hA (by linarith : (0:ℝ) ≤ r)) (by linarith : (0:ℝ) ≤ SubmoduleFinrankCondition + SubMembershipMemPtsCondition),
      mul_le_mul_of_nonneg_left h3.le (by linarith : (0:ℝ) ≤ r)]

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
