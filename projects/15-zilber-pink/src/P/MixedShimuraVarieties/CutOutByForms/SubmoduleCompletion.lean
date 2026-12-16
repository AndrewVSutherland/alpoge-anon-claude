import P.MixedShimuraVarieties.CutOutByForms.ElimRed

set_option autoImplicit false
namespace MixedShimuraBounds
open PureShimuraBounds (ContainsSpecialLinearImpl A submoduleCompletion casesZero mvPolynomialPolynomial IsAlgebraicSubringCondition)
open SiegelOptimalBounds (E)
variable {F : ℕ → ℕ} {R R' k m n : ℕ}
theorem ackBound_15 (k x : ℕ) : SiegelOptimalBounds.iteratedTower k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    have e : ack 4 (x + (k + 1)) = ack 3 (ack 4 (x + k)) := ack_succ_succ 3 _
    have := Nat.pow_le_pow_right two_pos ih
    have h : 1 ≤ 2 ^ ack 4 (x + k) := Nat.one_le_two_pow
    rw [e, ack_three, pow_add, SiegelOptimalBounds.iteratedTower]; omega
theorem ackBound_16 (k R : ℕ) : E k R ≤ ack 5 (R + 2 * k) := by
  induction k with
  | zero => exact (lt_ack_right 5 R).le
  | succ k ih =>
    have e : ∀ y, ack 5 (y + 1) = ack 4 (ack 5 y) := ack_succ_succ 4
    have := ack_mono_left (E k R) (show 2 ≤ 4 by norm_num)
    simp only [ack_two] at this
    rw [show R + 2 * (k + 1) = R + 2 * k + 1 + 1 by ring, e, e]
    exact (ackBound_15 _ _).trans (ack_mono_right 4 ((show E k R + E k R ≤ _ by omega).trans (this.trans (ack_mono_right 4 ih))))
theorem ackBound_13 (h : 2 * k ≤ R) (h0 : 0 < R) : E k R ≤ ack 6 R := by
  obtain ⟨R, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  have := ack_mono_left R (show 2 ≤ 6 by norm_num)
  simp only [ack_two] at this
  exact ((ackBound_16 _ _).trans (ack_mono_right 5 (show _ ≤ ack 6 R by omega))).trans (ack_succ_succ 5 R).ge
theorem monotoneIterateOfIdLeLtAckRightLe_2 (h : m ≤ n) (R : ℕ) : A m R ≤ A n R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem impOfNatLe_2 {z : ℂ} (h : IsAlgebraicSubringCondition R z) (l : R ≤ R') : IsAlgebraicSubringCondition R' z :=
  let ⟨P, a, b, c, d⟩ := h; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩
variable (g : submoduleCompletion F)
include g
theorem rStrictBound (R : ℕ) : R < F R := (lt_ack_right 6 R).trans_le ((monotoneIterateOfIdLeLtAckRightLe_2 (m := 1) (n := 9) (by norm_num) R).trans (g.le R))
theorem powBoundInProof_28 (h : m ≤ n) (R : ℕ) : F^[m] R ≤ F^[n] R := Function.monotone_iterate_of_id_le (fun x => (rStrictBound g x).le) h R
theorem powBoundInProof_66 (h : R' ≤ F^[m] R) : F R' ≤ F^[m + 1] R := (g.mono h).trans (Function.iterate_succ_apply' F m R).ge
theorem ackBoundPowBound (b : ContainsSpecialLinearImpl R') (h : R' ≤ F^[m] R) (l : k ≤ 999 := by norm_num) : E k R' ≤ F^[m + 1] R :=
  have : 65536 ≤ R' := b
  (((ackBound_13 (by omega) (by omega)).trans (monotoneIterateOfIdLeLtAckRightLe_2 (m := 1) (n := 9) (by norm_num) R')).trans (g.le R')).trans (powBoundInProof_66 g h)
theorem powBoundInProof_22 (n R : ℕ) : A (9 * n) R ≤ F^[n] R := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [show 9 * (n + 1) = 9 + 9 * n by ring, A, Function.iterate_add_apply]
    exact (g.le _).trans (powBoundInProof_66 g ih)
theorem powBoundInProof_285 (h : m ≤ 99 * (R + 1)) : F^[m] R ≤ PureShimuraBounds.mvPolynomialPolynomial (casesZero F) R := by
  rw [PureShimuraBounds.mvPolynomialPolynomial, casesZero, ← Function.iterate_mul]
  exact powBoundInProof_28 g (h.trans (Nat.mul_le_mul_left _ ((rStrictBound g R).trans_le (powBoundInProof_28 (m := 1) (n := 99) g (by norm_num) R)))) R
theorem submoduleCompletion_2 : submoduleCompletion (casesZero F) := ⟨g.mono.iterate 99, fun R => (g.le R).trans (powBoundInProof_28 (m := 1) (n := 99) g (by norm_num) R)⟩
theorem submoduleCompletion_5 : submoduleCompletion (PureShimuraBounds.mvPolynomialPolynomial F) := ⟨fun _ _ h => (g.mono.iterate _ h).trans (powBoundInProof_28 g (g.mono h) _),
  fun R => (g.le R).trans (powBoundInProof_28 (m := 1) g (Nat.zero_lt_of_lt (rStrictBound g R)) R)⟩
end MixedShimuraBounds
