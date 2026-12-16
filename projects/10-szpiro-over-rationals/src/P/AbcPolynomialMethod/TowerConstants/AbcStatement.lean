import P.AbcPolynomialMethod.TowerConstants.AbcStatementNaturalInequalityAt
import P.AbcPolynomialMethod.DerivativeIdealElimination.Elim
import P.AbcPolynomialMethod.TowerConstants.RelativeInequalityAtTowerCondition

namespace Arithmetic.SubIffFamCondition_2
open E WittCoordinateVanishing

theorem abcStatementRelativeInequalityAt_5 (hL : DenseGeometryEstimates.MaxLogCondition_2) (d t : ℕ) :
    AbcStatement.RelativeInequalityAt d (1 / (t + 1)) (lamIdentity_6 towerConstantsSize d t) :=
  abcStatementRelativeInequalityAt arithmeticInProof_46 hL monicConditionSubmodule d t

theorem abcStatementNaturalInequalityAt_4 (hL : DenseGeometryEstimates.MaxLogCondition_2) (n : ℕ) :
    AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 3 (10 ^ 6 * (n + 2)) : ℕ) :=
  abcStatementNaturalInequalityAt_3 arithmeticInProof_46 hL monicConditionSubmodule n

theorem abcStatement_2 (hL : DenseGeometryEstimates.MaxLogCondition_2) : AbcStatement.NaturalInequalityAtTowerCondition ∧ AbcStatement.RelativeInequalityAtTowerCondition :=
  ⟨abcStatementNaturalInequalityAt_4 hL, fun d t F _ _ hF x h0 h1 => (abcStatementRelativeInequalityAt_5 hL d t F hF x h0 h1).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((towerConstantsLamIdentity d t).le.trans
      (E.LamIdentityAbcStatementCondition.monotoneTower 2 (Nat.sub_le _ 1)))) (zero_le_one.trans (modularFormCard.oneBound_5 F))))⟩

end Arithmetic.SubIffFamCondition_2
