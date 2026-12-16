import Mathlib

set_option autoImplicit false
namespace UniformPoints.W
def ackIterateSuccApply (k j x : ℕ) : ℕ := (ack k)^[j] x
variable {k k' j j' x x' a b C : ℕ}
theorem ackIdentity_2 : ackIterateSuccApply k j x = (ack k)^[j] x := rfl
theorem addEqAck_2 : ackIterateSuccApply k (j + 1) x = ack k (ackIterateSuccApply k j x) := Function.iterate_succ_apply' _ j x
theorem addIdentity_425 : ackIterateSuccApply k j (ackIterateSuccApply k j' x) = ackIterateSuccApply k (j + j') x := (Function.iterate_add_apply _ j j' x).symm
theorem xBound_9 : x ≤ ackIterateSuccApply k j x := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right k x).le) j x
theorem ackMonoRightIterateLeOfLeLe (e : k ≤ k') (h : j ≤ j') (h' : x ≤ x') : ackIterateSuccApply k j x ≤ ackIterateSuccApply k' j' x' := ((ack_mono_right k).iterate_le_of_le (fun y => ack_mono_left y e) j x).trans
  (((ack_mono_right k').iterate j h').trans (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right k' x).le) h x'))
theorem ackBound_25 : ackIterateSuccApply k j x ≤ ack (k + 1) (j + x) := by
  induction j with
  | zero => exact (Nat.zero_add x).symm ▸ (lt_ack_right _ _).le
  | succ n ih =>
    rw [addEqAck_2, Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right _ ih
theorem logHeightLeLog : 2 ^ x ≤ ack 3 x := by
  have := Nat.one_le_two_pow (n := x)
  rw [ack_three, pow_add]
  omega
theorem factorialBound (e : 6 ≤ k) : (x + 2) ^ (x + 2) ≤ ack k x ∧ 250 ≤ ack k x := by
  have p : ackIterateSuccApply 3 3 x ≤ ack k x := ackBound_25.trans (((ack_mono_right 4 (by have := add_lt_ack (4 + 1) x; omega)).trans_eq (ack_succ_succ 4 x).symm).trans
    ((ack_succ_right_le_ack_succ_left 5 x).trans (ack_mono_left x e)))
  have q : 2 * x + 4 ≤ ack 3 x := by
    have := ack_strictMono_left x (show 2 < 3 by omega)
    simp only [ack_two] at this
    omega
  have t : x + 2 ≤ 2 ^ (x + 2) := Nat.lt_two_pow_self.le
  have r : (x + 2) * (x + 2) ≤ ack 3 (ack 3 x) := (Nat.mul_le_mul t t).trans ((pow_add 2 _ _).symm.trans_le ((Nat.pow_le_pow_right two_pos (by omega)).trans logHeightLeLog))
  refine ⟨(Nat.pow_le_pow_left t _).trans ((pow_mul 2 _ _).symm.trans_le ((Nat.pow_le_pow_right two_pos r).trans (logHeightLeLog.trans p))), le_trans ?_ p⟩
  have s : 16 ≤ ack 3 (ack 3 x) := (Nat.pow_le_pow_right two_pos (show 4 ≤ ack 3 x by omega)).trans logHeightLeLog
  exact le_trans (by norm_num) ((Nat.pow_le_pow_right two_pos s).trans logHeightLeLog)
attribute [irreducible] ackIterateSuccApply
abbrev E := ackIterateSuccApply 7
abbrev Bd (k j x a : ℕ) : Prop := a ≤ ackIterateSuccApply k j x
namespace Bd
theorem subInProof_2 (h : a ≤ x := by omega) : Bd k j x a := h.trans xBound_9
theorem mono (h : Bd k j x a) (e : j ≤ j' := by norm_num) : Bd k j' x a := h.trans (ackMonoRightIterateLeOfLeLe le_rfl e le_rfl)
theorem eNNRealIdentity (h : C ≤ ackIterateSuccApply k' j' a) (ha : Bd k j x a) (e : k' ≤ k := by omega) : Bd k (j' + j) x C := (h.trans (ackMonoRightIterateLeOfLeLe e le_rfl ha)).trans_eq addIdentity_425
theorem ackBound (h : a ≤ 250 := by norm_num) (e : 6 ≤ k := by omega) : Bd k (j + 1) x a := (h.trans (factorialBound e).2).trans_eq addEqAck_2.symm
theorem pow (ha : Bd k j x a) (hb : Bd k j x b) (e : 6 ≤ k := by omega) : Bd k (j + 1) x (a ^ b) :=
  ((Nat.pow_le_pow_left (Nat.le_add_right_of_le ha) _).trans ((Nat.pow_le_pow_right (by omega) (Nat.le_add_right_of_le hb)).trans (factorialBound e).1)).trans_eq addEqAck_2.symm
theorem sNeMass (h : a ≤ (ackIterateSuccApply k j x + 2) * (ackIterateSuccApply k j x + 2)) (e : 6 ≤ k) : Bd k (j + 1) x a :=
  (h.trans ((pow_two _).symm.trans_le ((Nat.pow_le_pow_right (by omega) (by omega)).trans (factorialBound e).1))).trans_eq addEqAck_2.symm
theorem mul (ha : Bd k j x a) (hb : Bd k j x b) (e : 6 ≤ k := by omega) : Bd k (j + 1) x (a * b) := sNeMass (Nat.mul_le_mul (Nat.le_add_right_of_le ha) (Nat.le_add_right_of_le hb)) e
theorem add (ha : Bd k j x a) (hb : Bd k j x b) (e : 6 ≤ k := by omega) : Bd k (j + 1) x (a + b) := sNeMass (by nlinarith) e
theorem succImpl (ha : Bd k j x a) (h : b ≤ 4 := by omega) (e : 6 ≤ k := by omega) : Bd k (j + 1) x (a + b) := sNeMass (by nlinarith) e
theorem cardEqAlgebraMap (ha : Bd k j x a) (e : 6 ≤ k := by omega) : Bd k (j + 1) x a.factorial := (Nat.factorial_le_pow a).trans (pow ha ha e)
theorem max (ha : Bd k j x a) (hb : Bd k j x b) : Bd k j x (max a b) := max_le ha hb
theorem isHomogeneousEqMatrix (h : C ≤ ackIterateSuccApply k b a) (ha : Bd (k + 1) j x a) (hb : Bd (k + 1) j x b) (e : 5 ≤ k := by omega) : Bd (k + 1) (j + 2) x C :=
  (h.trans (ackBound_25.trans (ack_mono_right _ (add hb ha)))).trans_eq addEqAck_2.symm
theorem oInclusion (f : ℕ → ℕ) (h : ∀ i, f (i + 1) ≤ ackIterateSuccApply k j (f i)) (i : ℕ) : Bd k (j * i) (f 0) (f i) := by
  induction i with
  | zero => exact xBound_9
  | succ i ih => exact (eNNRealIdentity (h i) ih).mono (le_of_eq (by ring))
end Bd
example (s : ℕ) : (s + 2) ^ (s + 2) ^ 9 ≤ E (100 ^ 1) s := Bd.mono (j := 3) (.pow (.succImpl .subInProof_2) (.pow (.succImpl .subInProof_2) .ackBound))
end UniformPoints.W
