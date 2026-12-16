import P.TranscendenceValuations.CurvePlaces.LeAddRightOfLeAck
set_option autoImplicit false

namespace UniformPoints.AckSuccZeroAckSuccSuccTheory.W
open UniformPoints.W

theorem specialisesElim {f : ℕ → ℕ → ℕ} (fb : ∀ n m, f n m ≤ E (100 ^ 8) (n + m)) {M : ℕ → ℕ} (ModelElimCondition : ∀ n, M (n + 1) = f n (M n) * M n) (n : ℕ) :
    n + 1 + M (n + 1) ≤ ackIterateSuccApply 7 (100 ^ 8 + 3) (n + M n) := by
  have h1 : Bd 7 (100 ^ 8) (n + M n) (f n (M n)) := fb n (M n)
  have h2 : Bd 7 (100 ^ 8) (n + M n) (M n) := Bd.subInProof_2 (Nat.le_add_left _ _)
  have h3 : Bd 7 (100 ^ 8 + 1) (n + M n) n := Bd.subInProof_2 (Nat.le_add_right _ _)
  have h4 : Bd 7 (100 ^ 8 + 1 + 1 + 1) (n + M n) (n + f n (M n) * M n + 1) := Bd.succImpl (Bd.add h3 (Bd.mul h1 h2))
  calc n + 1 + M (n + 1) = n + f n (M n) * M n + 1 := by rw [ModelElimCondition]; ring
    _ ≤ ackIterateSuccApply 7 (100 ^ 8 + 1 + 1 + 1) (n + M n) := h4
    _ ≤ ackIterateSuccApply 7 (100 ^ 8 + 3) (n + M n) := ackMonoRightIterateLeOfLeLe le_rfl (by norm_num) le_rfl

theorem powLeAck_16 : 100 ^ 8 + 12 ≤ ack 8 1 := by
  have e : ack 8 1 = ack 7 (ack 8 0) := ack_succ_succ 7 0
  have h0 : 250 ≤ ack 8 0 := (factorialBound (k := 8) (x := 0) (by norm_num)).2
  rw [e]
  calc 100 ^ 8 + 12 ≤ 252 ^ 252 := by norm_num
    _ ≤ (ack 8 0 + 2) ^ (ack 8 0 + 2) := (Nat.pow_le_pow_left (by omega) 252).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ ack 7 (ack 8 0) := (factorialBound (k := 7) (by norm_num)).1

theorem fderivIdentity {f : ℕ → ℕ → ℕ} (fb : ∀ n m, f n m ≤ E (100 ^ 8) (n + m)) {M : ℕ → ℕ} (M0 : M 0 = 1) (ModelElimCondition : ∀ n, M (n + 1) = f n (M n) * M n) :
    ∀ n, ackIterateSuccApply 7 8 (n + 1 + M (n + 1)) ≤ ack 9 (n + 1) := by
  intro n
  induction n with
  | zero =>
    have s := specialisesElim fb ModelElimCondition 0
    rw [M0] at s
    have e1 : ack 9 (0 + 1) = ack 8 (ack 9 0) := ack_succ_succ 8 0
    have e0 : ack 9 0 = ack 8 1 := ack_succ_zero 8
    calc ackIterateSuccApply 7 8 (0 + 1 + M (0 + 1)) ≤ ackIterateSuccApply 7 8 (ackIterateSuccApply 7 (100 ^ 8 + 3) (0 + 1)) := ackMonoRightIterateLeOfLeLe le_rfl le_rfl s
      _ = ackIterateSuccApply 7 (8 + (100 ^ 8 + 3)) (0 + 1) := addIdentity_425
      _ ≤ ack 8 (8 + (100 ^ 8 + 3) + (0 + 1)) := ackBound_25
      _ ≤ ack 8 (ack 8 1) := ack_mono_right 8 (by linarith [powLeAck_16])
      _ = ack 9 (0 + 1) := by rw [e1, e0]
  | succ n ih =>
    have s := specialisesElim fb ModelElimCondition (n + 1)
    have t : Bd 7 (0 + 1 + 1) (n + 1 + M (n + 1)) (100 ^ 8) := Bd.pow (Bd.ackBound (j := 0)) (Bd.ackBound (j := 0))
    have u : Bd 7 (0 + 1 + 1 + 1 + 1) (n + 1 + M (n + 1)) (100 ^ 8 + (n + 1 + M (n + 1)) + 11) :=
      Bd.add (Bd.add t (Bd.subInProof_2 le_rfl)) (Bd.ackBound (j := 0 + 1 + 1))
    have hx : 8 + (100 ^ 8 + 3) + (n + 1 + M (n + 1)) ≤ ackIterateSuccApply 7 8 (n + 1 + M (n + 1)) := by
      calc 8 + (100 ^ 8 + 3) + (n + 1 + M (n + 1)) = 100 ^ 8 + (n + 1 + M (n + 1)) + 11 := by ring
        _ ≤ ackIterateSuccApply 7 8 (n + 1 + M (n + 1)) := Bd.mono u (by norm_num)
    have e : ack 9 (n + 1 + 1) = ack 8 (ack 9 (n + 1)) := ack_succ_succ 8 (n + 1)
    calc ackIterateSuccApply 7 8 (n + 1 + 1 + M (n + 1 + 1)) ≤ ackIterateSuccApply 7 8 (ackIterateSuccApply 7 (100 ^ 8 + 3) (n + 1 + M (n + 1))) := ackMonoRightIterateLeOfLeLe le_rfl le_rfl s
      _ = ackIterateSuccApply 7 (8 + (100 ^ 8 + 3)) (n + 1 + M (n + 1)) := addIdentity_425
      _ ≤ ack 8 (8 + (100 ^ 8 + 3) + (n + 1 + M (n + 1))) := ackBound_25
      _ ≤ ack 8 (ack 9 (n + 1)) := ack_mono_right 8 (le_trans hx ih)
      _ = ack 9 (n + 1 + 1) := e.symm

theorem valuationLePow {f : ℕ → ℕ → ℕ} (fb : ∀ n m, f n m ≤ E (100 ^ 8) (n + m)) {M : ℕ → ℕ} (M0 : M 0 = 1) (ModelElimCondition : ∀ n, M (n + 1) = f n (M n) * M n) (n : ℕ) :
    (n + 2) * (M (n + 1) + 1) ^ 2 ≤ ack 9 (n + 1) := by
  have a : Bd 7 (0 + 1 + 1) (n + 1 + M (n + 1)) (n + 1 + 1) := Bd.mono (Bd.succImpl (j := 0) (Bd.subInProof_2 (Nat.le_add_right _ _))) (by norm_num)
  have b : Bd 7 (0 + 1) (n + 1 + M (n + 1)) (M (n + 1) + 1) := Bd.succImpl (j := 0) (Bd.subInProof_2 (Nat.le_add_left _ _))
  have h : Bd 7 (0 + 1 + 1 + 1) (n + 1 + M (n + 1)) ((n + 1 + 1) * ((M (n + 1) + 1) * (M (n + 1) + 1))) := Bd.mul a (Bd.mul b b)
  calc (n + 2) * (M (n + 1) + 1) ^ 2 = (n + 1 + 1) * ((M (n + 1) + 1) * (M (n + 1) + 1)) := by ring
    _ ≤ ackIterateSuccApply 7 (0 + 1 + 1 + 1) (n + 1 + M (n + 1)) := h
    _ ≤ ackIterateSuccApply 7 8 (n + 1 + M (n + 1)) := ackMonoRightIterateLeOfLeLe le_rfl (by norm_num) le_rfl
    _ ≤ ack 9 (n + 1) := fderivIdentity fb M0 ModelElimCondition n
end UniformPoints.AckSuccZeroAckSuccSuccTheory.W
