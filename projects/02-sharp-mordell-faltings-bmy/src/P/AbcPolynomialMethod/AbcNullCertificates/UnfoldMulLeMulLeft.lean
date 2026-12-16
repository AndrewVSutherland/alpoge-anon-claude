module
public import P.AbcPolynomialMethod.AbcNullCertificates.ComputableFactorialCondition

@[expose] public section

namespace Arithmetic.BinaryForms.MonicCondition

namespace ArithmeticMonicConditionCondition_5

theorem addLeLog_4 (q : ℕ) : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self

end ArithmeticMonicConditionCondition_5

theorem unfoldMulLeMulLeft : ArithmeticMonicConditionCondition_5 := by
  intro q
  have h := ArithmeticMonicConditionCondition_5.addLeLog_4 q
  unfold arithmeticMonicCondition_2 arithmeticMonicCondition_4
  constructor
  · calc 8 * (q + 1) * 2 = 16 * (q + 1) := by ring
      _ ≤ 16 * 2 ^ q := Nat.mul_le_mul_left 16 h
      _ = 2 ^ (q + 4) := by ring
  · calc 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((q + 4 + 1) * 2) = (q + 1) * 2 ^ (2 * q + 16) := by ring
      _ ≤ 2 ^ q * 2 ^ (2 * q + 16) := Nat.mul_le_mul_right _ h
      _ = 2 ^ (3 * q + 16) := by ring

end Arithmetic.BinaryForms.MonicCondition
