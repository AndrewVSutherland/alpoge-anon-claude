import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound
import P.ResidueGeometry.PrimeErrorTerms.UnfoldSubmodule

namespace Arithmetic.E.RuleSystemTransfer
open Arithmetic.E

theorem powBoundInProof_1030 (m : ℕ) : 100 * m ^ 3 ≤ 2 ^ (3 * m + 7) := by
  have hm : m ^ 3 ≤ (2 ^ m) ^ 3 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := m)).le 3
  calc 100 * m ^ 3 ≤ 2 ^ 7 * (2 ^ m) ^ 3 := Nat.mul_le_mul (by norm_num) hm
    _ = 2 ^ (3 * m + 7) := by rw [← pow_mul, ← pow_add, Nat.mul_comm m 3, Nat.add_comm]

theorem powBoundInProof_1347 (m k : ℕ) : (100 * m ^ 3) ^ k ≤ 2 ^ ((3 * m + 7) * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (powBoundInProof_1030 m) k

theorem powBoundInProof_1176 (m : ℕ) :
    2 * (100 * m ^ 3) ^ 200 ≤ 2 ^ (100000 * m + 100000) :=
  calc 2 * (100 * m ^ 3) ^ 200 ≤ 2 * 2 ^ ((3 * m + 7) * 200) :=
        Nat.mul_le_mul_left 2 (powBoundInProof_1347 m 200)
    _ = 2 ^ ((3 * m + 7) * 200 + 1) := (pow_succ' 2 _).symm
    _ ≤ 2 ^ (100000 * m + 100000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem logIdentity_150 (m : ℕ) : Real.log (auxiliaryConstant m : ℝ) = (2 : ℝ) ^ (100000 * m + 100000) * Real.log 2 := by
  simp only [auxiliaryConstant, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

theorem auxiliaryConstantUnfold : AuxiliaryConstantSubmoduleCondition := by
  intro n m J hnm hJImpl
  have hP : (0 : ℝ) < (auxiliaryConstant m : ℝ) := by
    have : 0 < auxiliaryConstant m := by unfold auxiliaryConstant; exact Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero)
    exact_mod_cast this
  refine ⟨((Nat.cast_le (α := ℝ)).2 (Arithmetic.E.PairMemDomUpperData.unfoldSubmodule_2 n m hnm)).trans hJImpl, ?_, ?_⟩
  · have differentiableOnEqExp : Real.log (auxiliaryConstant m : ℝ) ≤ Real.log J := Real.log_le_log hP hJImpl
    rw [logIdentity_150] at differentiableOnEqExp
    have hR : (2 : ℝ) * ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ (2 : ℝ) ^ (100000 * m + 100000) := by
      exact_mod_cast powBoundInProof_1176 m
    have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hA0Impl : (0 : ℝ) ≤ (2 : ℝ) ^ (100000 * m + 100000) := pow_nonneg zero_le_two _
    have hClosedBallMembership : (0 : ℝ) ≤ ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 := pow_nonneg (Nat.cast_nonneg _) _
    generalize (2 : ℝ) ^ (100000 * m + 100000) = A at hR hA0Impl differentiableOnEqExp
    generalize ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 = X at hR hClosedBallMembership ⊢
    calc X ≤ A * (1 / 2) := by linarith
      _ ≤ A * Real.log 2 := mul_le_mul_of_nonneg_left hl hA0Impl
      _ ≤ Real.log J := differentiableOnEqExp
  · have hE : (3 * m + 7) * 12 ≤ 2 ^ (100000 * m + 100000) := by
      have := Nat.lt_two_pow_self (n := 100000 * m + 100000)
      omega
    unfold auxiliaryConstant
    exact (powBoundInProof_1347 m 12).trans (Nat.pow_le_pow_right (by norm_num) hE)

theorem arithmeticCondition_120 : ArithmeticCondition_508 := fun _ => auxiliaryConstantUnfold

end Arithmetic.E.RuleSystemTransfer
