import P.AbcPolynomialMethod.TowerConstants.AbcStatementTowerCondition2
import P.GaussianGeometryMethod.DependencyMatrices.ConstantMConditionAuxiliary
import P.AbcPolynomialMethod.TowerConstants.Below

namespace Arithmetic.TowerConstantsImpl

theorem cardCondition_60 : CardCondition_10 E.RuleSystemTransfer.maxSubmoduleConstantFamily :=
  fun _ _ hT hτ hι hn => E.RuleSystemTransfer.cardLeRfl E.RuleSystemTransfer.filterInProof_2 hT hτ hι hn

section
variable (hL : AbcStatementRelativeInequalityAt) (hH : CardConditionCondition_2) (hF : AbcStatementRelativeInequalityAt_5) (hT : LamIdentityAbcStatementCondition)
include hL hH hF

theorem cardConditionArithmetic : CardCondition_6 IntegerPrimeVanishingCriterion towerConstantsSize := hH _ (hL _ cardCondition_60)

theorem abcStatementRelativeInequalityAt_6 (d t : ℕ) : AbcStatement.RelativeInequalityAt d (1 / (t + 1)) (lamIdentity_11 d t) :=
  hF _ (cardConditionArithmetic hL hH hF) d t

include hT

theorem abcStatementStrictBound (d t : ℕ) : AbcStatement.RelativeInequalityAt d (1 / (t + 1)) (lamIdentity_11 d t) ∧
    lamIdentity_11 d t < AbcStatement.tower 3 (10 ^ 5 * 2 ^ d * (t + 2)) :=
  ⟨abcStatementRelativeInequalityAt_6 hL hH hF d t, (hT d t).trans_le (E.LamIdentityAbcStatementCondition.monotoneTower 3 (Nat.sub_le _ _))⟩

theorem abcStatementNaturalInequalityAt_2 (hN : AbcStatementTowerCondition_5) (n : ℕ) :
    AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 4 (2 * 10 ^ 5 * (n + 2)) : ℕ) := by
  have e : 10 ^ 5 * 2 ^ 1 * (n + 2) - 1 + 1 = 2 * 10 ^ 5 * (n + 2) := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    ring
  have h := hN n _ _ (hT 1 n) (abcStatementRelativeInequalityAt_6 hL hH hF 1 n)
  rwa [e] at h

end

end Arithmetic.TowerConstantsImpl
