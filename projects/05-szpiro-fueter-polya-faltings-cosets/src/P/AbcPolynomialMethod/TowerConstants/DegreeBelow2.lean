import P.AbcPolynomialMethod.TowerConstants.DegreeBelow

namespace Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
open Arithmetic.BinaryForms Arithmetic.E.LamIdentityAbcStatementCondition

private theorem monicConditionBound (q t : ℕ) (hq : 3 ≤ q) : 20 ≤ monicCondition_2 q t := by
  unfold monicCondition_2 cardMaxCandidateOrder
  calc (20 : ℕ) ≤ 6 * 1 * 4 * 1 := by norm_num
    _ ≤ 6 * (t + 1) * (q + 1) * (MonicCondition.arithmeticMonicCondition q + 1) := by gcongr <;> omega

theorem degreeBelow : DegreeBelowInProof := by
  intro d q t hq hm
  have hl : monicCondition_2 q t ≤ monicCondition d q t := by unfold monicCondition; omega
  have hq' : q ≤ monicCondition d q t := by unfold monicCondition; omega
  have hy : 20 ≤ monicCondition d q t := (monicConditionBound q t hq).trans hl
  have n := @belowBelow 0 (monicCondition d q t) hy
  have L : BelowInProof 0 (monicCondition d q t) 0 (monicCondition_2 q t) := belowInProof (hl.trans Nat.lt_two_pow_self.le)
  have Q : BelowInProof 0 (monicCondition d q t) 0 q := belowInProof (hq'.trans Nat.lt_two_pow_self.le)
  have A : BelowInProof 0 (monicCondition d q t) 4 (MonicCondition.arithmeticMonicCondition_3 q + 2) :=
    (((n 7).mul Q).add (n 39)).lamInProof_2 (by unfold MonicCondition.arithmeticMonicCondition_3 MonicCondition.arithmeticMonicCondition_2 MonicCondition.arithmeticMonicCondition_4; omega)
  have M : BelowInProof 0 (monicCondition d q t) 6 (monicConditionMonicCondition q t) := belowInProof (by omega)
  have S : BelowInProof 0 (monicCondition d q t) 6 (2 ^ (2 * monicConditionMonicCondition q t)) := Nat.pow_le_pow_right two_pos hm
  have T := (n 8).mul ((M.add (n 1)).pow 2)
  exact (((((n 2).mul (T.mul (L.add A))).add (n 1)).up.belowMax S).lamInProof_2
    (monicConditionLePow (2 * monicConditionMonicCondition q t) (2 * (8 * (monicConditionMonicCondition q t + 1) ^ 2 * (monicCondition_2 q t + (MonicCondition.arithmeticMonicCondition_3 q + 2)))))).mono
    (by decide)

end Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
