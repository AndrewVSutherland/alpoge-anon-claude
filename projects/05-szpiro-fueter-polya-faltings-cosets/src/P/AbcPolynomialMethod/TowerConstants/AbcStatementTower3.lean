import P.AbcPolynomialMethod.TowerConstants.AbcStatementTower4
import P.AbcPolynomialMethod.TowerConstants.AbcStatementTower2
import P.AbcPolynomialMethod.TowerConstants.UnfoldMonicCondition
import P.AbcPolynomialMethod.TowerConstants.DegreeBelow2
import P.AbcPolynomialMethod.TowerConstants.CardMaxCandidateOrder
import P.AbcPolynomialMethod.TowerConstants.MonicConditionGcongrLe2
import P.AbcPolynomialMethod.TowerConstants.MulLeMulLeftZeroLe
import P.AbcPolynomialMethod.TowerConstants.LeTransMulLeMulOfNonnegRight
import P.AbcPolynomialMethod.TowerConstants.EqZeroOrPosMonicCondition
import P.AbcPolynomialMethod.TowerConstants.HydefHm
import P.AbcPolynomialMethod.TowerConstants.MonicConditionGcongrLe
import P.AbcPolynomialMethod.TowerConstants.Corollaries
import P.AbcPolynomialMethod.TowerConstants.NaturalInequalityAtTower

namespace Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
open Arithmetic.BinaryForms

theorem constantZeroLeAbcStatement {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    blockSizeBoundSize arithmeticInProof_8 E.constantZero blockSize (MonicCondition.arithmeticMonicCondition q) (MonicCondition.sizeDepthFactorial q) (MonicCondition.factorialInProof_7 q) d q t ≤
      AbcStatement.tower 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) :=
  abcStatementBound_7 unfoldMonicCondition degreeBelow cardMaxCandidateOrder_2 monicConditionGcongrLe mulLeMulLeftZeroLe hq d t

theorem abcStatementTower_9 {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    NumberFieldFinrankCondition_23 d q (1 / (t + 1)) (AbcStatement.tower 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) : ℕ) :=
  abcStatementTower_5 unfoldMonicCondition degreeBelow cardMaxCandidateOrder_2 monicConditionGcongrLe mulLeMulLeftZeroLe leTransMulLeMulOfNonnegRight hq d t (MonicCondition.constantZeroBlockSize_2 hq d t)

theorem abcStatementTower_7 {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    NumberFieldFinrankCondition_23 d q (1 / (t + 1)) (AbcStatement.tower 3 (4 * (d + 50 * (q + 6) ^ 2 * (t + 2))) : ℕ) :=
  abcStatementTower_6 unfoldMonicCondition degreeBelow cardMaxCandidateOrder_2 mulLeMulLeftZeroLe leTransMulLeMulOfNonnegRight eqZeroOrPosMonicCondition hydefHm monicConditionGcongrLe_2
    (TowerConstantsImpl.cardConditionArithmetic ConstantTuple.SizedImpl.letILarge TowerConstantsImpl.constantHInProof TowerConstantsImpl.intermediateFieldRatFunc) hq d t

end Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
