import P.AbcPolynomialMethod.TowerConstants.DegreeBelow

namespace Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition

private theorem powBoundInProof_1872 {k n : ℕ} (h : 2 * k ≤ n) :
    2 * (4 ^ k - 1) ≤ 2 ^ (n + 1) := by
  have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  have hle : 2 ^ (2 * k) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h
  rw [pow_succ]
  omega

theorem unfoldMonicCondition : MonicConditionCondition_3 := by
  intro d q t _
  unfold monicConditionMonicCondition monicCondition BinaryForms.MonicCondition.sizeDepthFactorial BinaryForms.MonicCondition.arithmeticMonicCondition_2
  calc 2 * (4 ^ ((monicCondition_2 q t + (q + 4) + 1) / 2) - 1)
      ≤ 2 ^ (monicCondition_2 q t + q + 5 + 1) := powBoundInProof_1872 (by omega)
    _ ≤ 2 ^ (d + q + monicCondition_2 q t + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)

end Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
