import P.AbcPolynomialMethod.TowerConstants.DegreeBelow

namespace Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
open Arithmetic.BinaryForms

namespace MonicConditionCondition_4

theorem addIdentity_382 (q t : ℕ) : monicCondition_2 q t = 6 * (t + 1) * (q + 1) * (7 * q + 41) := by
  simp only [monicCondition_2, cardMaxCandidateOrder, MonicCondition.arithmeticMonicCondition, MonicCondition.arithmeticMonicCondition_3, MonicCondition.arithmeticMonicCondition_2, MonicCondition.arithmeticMonicCondition_4]
  ring

theorem addLePow_230 (q : ℕ) : 6 * (q + 1) * (7 * q + 41) ≤ 50 * (q + 6) ^ 2 := by
  nlinarith [Nat.zero_le q]

end MonicConditionCondition_4

theorem mulLeMulLeftZeroLe : MonicConditionCondition_4 := by
  intro d q t
  have h1 := MonicConditionCondition_4.addLePow_230 q
  have h2 : (t + 1) * (6 * (q + 1) * (7 * q + 41)) ≤ (t + 1) * (50 * (q + 6) ^ 2) :=
    Nat.mul_le_mul_left _ h1
  have h3 : q + 300 ≤ 50 * (q + 6) ^ 2 := by nlinarith [Nat.zero_le q]
  rw [monicCondition, MonicConditionCondition_4.addIdentity_382]
  nlinarith [h2, h3]

end Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
