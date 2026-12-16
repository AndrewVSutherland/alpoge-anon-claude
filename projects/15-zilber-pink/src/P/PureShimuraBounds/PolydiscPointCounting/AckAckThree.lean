import P.PureShimuraBounds.PolydiscPointCounting.ContainsSpecialLinear

set_option autoImplicit false
namespace PureShimuraBounds.ValInvImpTheory
variable {R a b j k : ℕ}
theorem mulEqDiagonal (x : ℕ) : x ^ x ≤ ack 6 x := by
  have t : ∀ y, 2 ^ y ≤ ack 3 y := fun y => by have := Nat.two_pow_pos y; rw [ack_three, pow_add]; omega
  have s : x * x ≤ ack 3 x := by
    have : x * x ≤ 2 * 2 ^ x := by
      induction x with
      | zero => simp
      | succ x h => have := @Nat.lt_two_pow_self x; rw [pow_succ]; nlinarith
    have := Nat.two_pow_pos x; rw [ack_three, pow_add]; omega
  exact ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le x).trans_eq (pow_mul ..).symm).trans ((t _).trans ((ack_mono_right 3 s).trans
    ((ack_ack_lt_ack_max_add_two 3 3 x).le.trans (ack_mono_left x (by decide)))))
theorem addEqAck : A (j + 1) R = ack 6 (A j R) := Function.iterate_succ_apply' ..
theorem addIdentity_4 : A j (A k R) = A (j + k) R := (Function.iterate_add_apply ..).symm
theorem monotoneIterateOfIdLeLtAckRightLe (h : j ≤ k) : A j R ≤ A k R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem powIdentity_2 (h : a ≤ R) : a ≤ A j R := h.trans (monotoneIterateOfIdLeLtAckRightLe (j := 0) j.zero_le)
theorem up (h : a ≤ A j R) (e : j ≤ k := by decide) : a ≤ A k R := h.trans (monotoneIterateOfIdLeLtAckRightLe e)
variable (B : ContainsSpecialLinearImpl R)
include B
theorem factorialBound : ContainsSpecialLinearImpl (A j R) := powIdentity_2 B
theorem coeffEqSupport (h : a ≤ 65536) : a ≤ A j R := powIdentity_2 (h.trans B)
theorem finrankEqSubmodule (p : a ≤ A j R) (q : b ≤ A j R) : a ^ b ≤ A (j + 1) R :=
  ((Nat.pow_le_pow_left p b).trans (Nat.pow_le_pow_right (coeffEqSupport B (by decide)) q)).trans (addEqAck ▸ mulEqDiagonal _)
theorem evalGtIdentity (p : a ≤ A j R) (q : b ≤ A j R) : a * b ≤ A (j + 1) R :=
  ((Nat.mul_le_mul p q).trans_eq (sq _).symm).trans (finrankEqSubmodule B le_rfl (coeffEqSupport B (by decide)))
theorem ad (p : a ≤ A j R) (q : b ≤ A j R) : a + b ≤ A (j + 1) R :=
  ((Nat.add_le_add p q).trans_eq (two_mul _).symm).trans (evalGtIdentity B (coeffEqSupport B (by decide)) le_rfl)
theorem traceEqZero (p : a ≤ A j R) : a.factorial ≤ A (j + 1) R := (Nat.factorial_le_pow a).trans (finrankEqSubmodule B p p)
omit B in
theorem leRflSuccLe {F : ℕ → ℕ} (g : submoduleCompletion F) (h : j ≤ 882) : A j (F R) ≤ casesZero F R := by
  have : ∀ i x, A (9 * i) x ≤ F^[i] x := fun i => by
    induction i with
    | zero => exact fun _ => le_rfl
    | succ i h => exact fun x => by rw [Function.iterate_succ_apply', mul_add, add_comm, ← addIdentity_4]; exact (g.le _).trans (g.mono (h x))
  exact (monotoneIterateOfIdLeLtAckRightLe h).trans (this 98 _)
end PureShimuraBounds.ValInvImpTheory
