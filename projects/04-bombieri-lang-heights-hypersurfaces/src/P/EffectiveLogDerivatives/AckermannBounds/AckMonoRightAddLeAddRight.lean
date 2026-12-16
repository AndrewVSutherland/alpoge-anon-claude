import P.EffectiveLogDerivatives.AckermannBounds.JumpBaseBoundCondition

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

private theorem mulLePow_42 (n : ℕ) : n * n ≤ 2 ^ (2 * n) := by
  have h : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le
  calc n * n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul h h
    _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]

private theorem powBoundInProof_1312 (n : ℕ) : n ^ n ≤ 2 ^ (2 ^ (2 * n)) := by
  calc n ^ n ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le n
    _ = 2 ^ (n * n) := by rw [← pow_mul]
    _ ≤ 2 ^ (2 ^ (2 * n)) := Nat.pow_le_pow_right (by norm_num) (mulLePow_42 n)

private theorem powLeAck_9 (x : ℕ) : 2 ^ x ≤ ack 3 x := by
  have h := powLeAck_6 (le_refl 3) x
  omega

private theorem powLeAck_7 (x : ℕ) : 2 ^ (2 ^ x) ≤ ack 4 (x + 1) := by
  calc 2 ^ (2 ^ x) ≤ ack 3 (2 ^ x) := powLeAck_9 _
    _ ≤ ack 3 (ack 3 x) := ack_mono_right 3 (powLeAck_9 x)
    _ ≤ ack 3 (ack 4 x) := ack_mono_right 3 (ack_mono_left x (by norm_num))
    _ = ack 4 (x + 1) := (ack_succ_succ 3 x).symm

theorem ackMonoRightAddLeAddRight : ValuationConditionCondition_17 := by
  refine ⟨fun a b h => ack_mono_right 13 (Nat.add_le_add_right h 5), fun b => ?_⟩
  show (b + 2) ^ (b + 2) ≤ ack 13 (b + 5)
  have h2 : ack 2 (b + 4) ≤ ack 13 (b + 4) := ack_mono_left (b + 4) (by norm_num)
  have h1 : 2 * (b + 2) + 1 ≤ ack 2 (b + 4) := by rw [ack_two]; omega
  calc (b + 2) ^ (b + 2) ≤ 2 ^ (2 ^ (2 * (b + 2))) := powBoundInProof_1312 _
    _ ≤ ack 4 (2 * (b + 2) + 1) := powLeAck_7 _
    _ ≤ ack 12 (ack 13 (b + 4)) := ack_le_ack (by norm_num) (h1.trans h2)
    _ = ack 13 (b + 5) := (ack_succ_succ 12 (b + 4)).symm

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
