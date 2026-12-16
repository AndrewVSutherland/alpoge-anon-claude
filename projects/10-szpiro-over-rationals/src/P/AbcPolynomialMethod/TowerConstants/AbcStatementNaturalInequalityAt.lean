import P.AbcPolynomialMethod.TowerConstants.IntermediateFieldRatFunc
import P.AbcPolynomialMethod.TowerConstants.Arithmetic3
import P.AbcPolynomialMethod.TowerConstants.CardLeSelfPow2
import P.AbcPolynomialMethod.TowerConstants.TowerConstantsLamIdentity
import P.AbcPolynomialMethod.TowerConstants.LetITransLe
import P.AbcPolynomialMethod.TowerConstants.LetILeTrans2
import P.AbcPolynomialMethod.TowerConstants.ConstantH

namespace Arithmetic.SubIffFamCondition_2
open E WittCoordinateVanishing

section
variable (hS : PrimeIsAlgClosedCondition arithmeticExplicitInequalities) (hL : DenseGeometryEstimates.MaxLogCondition_2)
include hS hL

theorem cardConditionArithmetic : TowerConstantsImpl.CardCondition_6 IntegerPrimeVanishingCriterion towerConstantsSize :=
  TowerConstantsImpl.constantHInProof _ (ConstantTuple.RuleSystem.letITransLe ConstantTuple.RuleSystem.letILeTrans hS _ (cardLeSelfPow (arithmeticInProof_12 hL)))

variable (hC : MvPolynomialMonicCondition MonicCondition.submoduleInProof_50 MonicCondition.inlInProof_6 factorialInProof_7)
include hC

theorem abcStatementRelativeInequalityAt (d t : ℕ) : AbcStatement.RelativeInequalityAt d (1 / (t + 1)) (lamIdentity_6 towerConstantsSize d t) :=
  intermediateFieldRatFunc hC _ (cardConditionArithmetic hS hL) d t

theorem abcStatementNaturalInequalityAt_3 (n : ℕ) : AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 3 (10 ^ 6 * (n + 2)) : ℕ) := by
  have e : 5 * 10 ^ 5 * 2 ^ 1 * (n + 2) - 1 + 1 = 10 ^ 6 * (n + 2) := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    ring
  have h := arithmeticInProof_129 n _ _ (towerConstantsLamIdentity 1 n) (abcStatementRelativeInequalityAt hS hL hC 1 n)
  rwa [e] at h
end

end Arithmetic.SubIffFamCondition_2
