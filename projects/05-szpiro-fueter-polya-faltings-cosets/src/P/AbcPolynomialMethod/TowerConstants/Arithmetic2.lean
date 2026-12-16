import P.AbcPolynomialMethod.TowerConstants.AbcStatementTowerCondition2
import P.NumberFieldHouses.IdealNormBounds.AbcStatementComputableRelativeAbc
import P.AbcPolynomialMethod.TowerConstants.Below

namespace Arithmetic.TowerConstantsImpl
open AbcStatement

theorem naturalInequalityAt {ε K K' : ℝ} (hK : K ≤ K') (h : NaturalInequalityAt ε K) : NaturalInequalityAt ε K' := by
  intro a b c ha hb hab habc
  refine (h a b c ha hb hab habc).trans ?_
  exact mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem towerBoundInProof_32 (x : ℕ) : 2 * tower 3 x ≤ tower 3 (x + 1) := by
  have h : tower 2 x + 1 ≤ tower 2 (x + 1) := E.LamIdentityAbcStatementCondition.towerBoundInProof_2 2 x 1
  calc 2 * tower 3 x = 2 ^ (tower 2 x + 1) := by
        rw [pow_succ, mul_comm]; rfl
    _ ≤ 2 ^ tower 2 (x + 1) := Nat.pow_le_pow_right two_pos h
    _ = tower 3 (x + 1) := rfl

theorem powLeTower_6 {A x : ℕ} (hA : A < tower 3 x) : 3 ^ A ≤ tower 4 (x + 1) := by
  calc 3 ^ A ≤ 4 ^ A := Nat.pow_le_pow_left (by norm_num) A
    _ = 2 ^ (2 * A) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ tower 3 (x + 1) :=
        Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left 2 hA.le).trans (towerBoundInProof_32 x))
    _ = tower 4 (x + 1) := rfl

theorem arithmeticInProof_129 : AbcStatementTowerCondition_5 := by
  intro n A x hA h
  refine naturalInequalityAt ?_ (E.PosMatrixSubData.arithmeticInProof_126 n A h)
  exact_mod_cast powLeTower_6 hA

end Arithmetic.TowerConstantsImpl
