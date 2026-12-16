import P.AbcPolynomialMethod.TowerConstants.MonicConditionBelowCondition

namespace Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
open Arithmetic.BinaryForms Arithmetic.E.LamIdentityAbcStatementCondition Arithmetic.TowerConstantsImpl

theorem abcStatementBound_18 (hD : MonicConditionCondition_3) (hK : DegreeBelowInProof) (hS : MonicConditionBelowCondition) (hB : MonicConditionCondition_4)
    (hA : MonicConditionCondition_5) (hT : MonicConditionBelowCondition_2) {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    monicConditionBlockSize towerConstantsSize d q t ≤ AbcStatement.tower 3 (4 * (d + 50 * (q + 6) ^ 2 * (t + 2))) := by
  have h := hD d q t hq
  refine (hT d q t hq h (hA d q t hq h) (hS d q t hq h (hK d q t hq h))).trans (monotoneTower 3 ?_)
  have := hB d q t
  omega

theorem abcStatementTower_6 (hD : MonicConditionCondition_3) (hK : DegreeBelowInProof) (hS : MonicConditionBelowCondition) (hB : MonicConditionCondition_4) (hM : ArithmeticVariantsCondition_23)
    (hF : CardConditionCondition_24) (hA : MonicConditionCondition_5) (hT : MonicConditionBelowCondition_2) (hC : CardCondition_6 IntegerPrimeVanishingCriterion towerConstantsSize) {q : ℕ}
    (hq : 3 ≤ q) (d t : ℕ) :
    NumberFieldFinrankCondition_23 d q (1 / (t + 1)) (AbcStatement.tower 3 (4 * (d + 50 * (q + 6) ^ 2 * (t + 2))) : ℕ) :=
  hM _ _ _ _ _ (Nat.cast_le.2 (abcStatementBound_18 hD hK hS hB hA hT hq d t)) (hF _ hC d q t hq)

end Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
