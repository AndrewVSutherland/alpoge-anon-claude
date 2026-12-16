import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.MinFactorialAckCondition

namespace Arithmetic.AbelianHeights

open ThetaEmbeddingBounds

private theorem ackIdentity_7 (n : ℕ) : ack 4 (n + 1) = 2 ^ (ack 4 n + 3) - 3 := by
  rw [show ack 4 (n + 1) = ack 3 (ack 4 n) from ack_succ_succ 3 n, ack_three]

private theorem powLeAck_17 (n : ℕ) : 2 ^ n ≤ ack 4 n := by
  induction n with
  | zero =>
    rw [show ack 4 0 = ack 3 1 from ack_succ_zero 3, ack_three]
    norm_num
  | succ n ih =>
    rw [ackIdentity_7]
    have hn : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le
    have h1 : 2 ^ n ≤ 2 ^ ack 4 n := Nat.pow_le_pow_right (by norm_num) (hn.trans ih)
    have h2 : 2 ^ (ack 4 n + 3) = 8 * 2 ^ ack 4 n := by ring
    have h3 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have h4 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

private theorem powLeAck_7 (n : ℕ) : 2 ^ 2 ^ n ≤ ack 4 (n + 1) := by
  rw [ackIdentity_7]
  have h1 : 2 ^ 2 ^ n ≤ 2 ^ ack 4 n := Nat.pow_le_pow_right (by norm_num) (powLeAck_17 n)
  have h2 : 2 ^ (ack 4 n + 3) = 8 * 2 ^ ack 4 n := by ring
  have h4 : 1 ≤ 2 ^ 2 ^ n := Nat.one_le_two_pow
  omega

private theorem addLePow_60 (g : ℕ) : g * g + 5 * g + 10 ≤ 2 ^ (g + 4) := by
  induction g with
  | zero => norm_num
  | succ n ih =>
    have h : 2 ^ (n + 1 + 4) = 2 * 2 ^ (n + 4) := by ring
    rw [h]
    nlinarith

private theorem factorialLePow_3 (g : ℕ) :
    (g + 2).factorial ≤ 2 ^ ((g + 2) * (g + 2)) := by
  calc (g + 2).factorial ≤ (g + 2) ^ (g + 2) := Nat.factorial_le_pow _
    _ ≤ (2 ^ (g + 2)) ^ (g + 2) := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    _ = 2 ^ ((g + 2) * (g + 2)) := (pow_mul _ _ _).symm

theorem unfoldFactorial : FactorialAckCondition_2 := by
  intro g
  unfold ExplicitAbelianVarieties.factorialInProof ackInProof_2
  calc 4 * (2 ^ (g + 4) * (g + 2).factorial) = 2 ^ (g + 6) * (g + 2).factorial := by ring
    _ ≤ 2 ^ (g + 6) * 2 ^ ((g + 2) * (g + 2)) :=
      Nat.mul_le_mul_left _ (factorialLePow_3 g)
    _ = 2 ^ (g * g + 5 * g + 10) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ 2 ^ (g + 4) := Nat.pow_le_pow_right (by norm_num) (addLePow_60 g)
    _ ≤ ack 4 (g + 5) := powLeAck_7 (g + 4)

end Arithmetic.AbelianHeights

