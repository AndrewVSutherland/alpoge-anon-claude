import P.AbcPolynomialMethod.TowerConstants.SizeSizes
import P.AbcPolynomialMethod.TowerConstants.Arithmetic2

namespace Arithmetic.SubIffFamCondition_2
open AbcStatement

theorem arithmeticInProof_129 : AbcStatementTowerCondition_5 := by
  intro n A x hA h
  refine TowerConstantsImpl.naturalInequalityAt ?_ (E.PosMatrixSubData.arithmeticInProof_126 n A h)
  have h₁ : tower 1 x + 1 ≤ tower 1 (x + 1) := E.LamIdentityAbcStatementCondition.towerBoundInProof_2 1 x 1
  have h₂ : 2 * tower 2 x ≤ tower 2 (x + 1) :=
    calc 2 * tower 2 x = 2 ^ (tower 1 x + 1) := by rw [pow_succ, mul_comm]; rfl
      _ ≤ 2 ^ tower 1 (x + 1) := Nat.pow_le_pow_right two_pos h₁
  have h₃ : 3 ^ A ≤ tower 3 (x + 1) :=
    calc 3 ^ A ≤ 4 ^ A := Nat.pow_le_pow_left (by norm_num) A
      _ = 2 ^ (2 * A) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ tower 2 (x + 1) := Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left 2 hA.le).trans h₂)
  exact_mod_cast h₃

end Arithmetic.SubIffFamCondition_2
