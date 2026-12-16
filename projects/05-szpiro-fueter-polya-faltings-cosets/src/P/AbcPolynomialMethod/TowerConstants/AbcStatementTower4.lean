import P.AbcPolynomialMethod.TowerConstants.DegreeBelow

namespace Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
open Arithmetic.BinaryForms Arithmetic.E.LamIdentityAbcStatementCondition

theorem abcStatementBound_7 (hD : MonicConditionCondition_3) (hK : DegreeBelowInProof) (hS : MonicConditionBelowCondition) (hT : BelowMonicConditionCondition)
    (hB : MonicConditionCondition_4) {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    constantZeroBlockSize d q t ≤ AbcStatement.tower 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) := by
  have h := hD d q t hq
  exact (hT d q t hq (hS d q t hq h (hK d q t hq h))).trans (monotoneTower 9 (hB d q t))

theorem abcStatementTower_5 (hD : MonicConditionCondition_3) (hK : DegreeBelowInProof) (hS : MonicConditionBelowCondition) (hT : BelowMonicConditionCondition)
    (hB : MonicConditionCondition_4) (hM : ArithmeticVariantsCondition_23) {q : ℕ} (hq : 3 ≤ q) (d t : ℕ)
    (hF : NumberFieldFinrankCondition_23 d q (1 / (t + 1)) (constantZeroBlockSize d q t)) :
    NumberFieldFinrankCondition_23 d q (1 / (t + 1)) (AbcStatement.tower 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) : ℕ) :=
  hM _ _ _ _ _ (Nat.cast_le.2 (abcStatementBound_7 hD hK hS hT hB hq d t)) hF

end Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
