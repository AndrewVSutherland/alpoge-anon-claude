import P.AbcPolynomialMethod.TowerConstants.AbcStatementNaturalInequalityAt2
import P.AbcPolynomialMethod.TowerConstants.ConstantH
import P.AbcPolynomialMethod.TowerConstants.IntermediateFieldRatFunc2
import P.AbcPolynomialMethod.TowerConstants.Arithmetic2
import P.AbcPolynomialMethod.TowerConstants.LamIdentityMonicConditionCondition
import P.AbcPolynomialMethod.TowerConstants.TwoPosLeAddRight
import P.AbcPolynomialMethod.TowerConstants.LetILarge2

namespace Arithmetic.TowerConstantsImpl
open AbcStatement

theorem relativeInequalityAtTower (d t : ℕ) : RelativeInequalityAt d (1 / (t + 1)) (lamIdentity_11 d t) ∧
    lamIdentity_11 d t < tower 3 (10 ^ 5 * 2 ^ d * (t + 2)) :=
  abcStatementStrictBound ConstantTuple.SizedImpl.letILarge constantHInProof intermediateFieldRatFunc (jumpInProof_11 lamIdentityMonicCondition) d t

theorem relativeAbcWithCoarseTowerPowAdd (d t : ℕ) : RelativeInequalityAt d (1 / (t + 1)) (tower 3 (10 ^ 5 * 2 ^ d * (t + 2)) : ℕ) :=
  fun F _ _ hF x h0 h1 => ((relativeInequalityAtTower d t).1 F hF x h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (relativeInequalityAtTower d t).2.le) (zero_le_one.trans (modularFormCard.oneBound_5 F))))

theorem naturalInequalityAtTower (n : ℕ) : NaturalInequalityAt (1 / (n + 1)) (tower 4 (2 * 10 ^ 5 * (n + 2)) : ℕ) :=
  abcStatementNaturalInequalityAt_2 ConstantTuple.SizedImpl.letILarge constantHInProof intermediateFieldRatFunc (jumpInProof_11 lamIdentityMonicCondition) arithmeticInProof_129 n

end Arithmetic.TowerConstantsImpl
