import P.PureShimuraBounds.EffectiveWitnesses.DifferentiableOnMetricCondition

set_option autoImplicit false
namespace PureShimuraBounds.J
variable {m i : ℕ} {F : Sc} {X : Sc → Prop}
theorem powLeAck_11 (h : 6 ≤ m) (b : i ≤ 9000) (R : ℕ) : 9 * 99 ^ i ≤ ack (m + 1) R := by
  have p : ∀ x, 2 ^ x ≤ ack 3 x := fun x => by have := Nat.two_pow_pos x; rw [ack_three, pow_add]; omega
  have a : 9 * 99 ^ i ≤ 2 ^ (4 + 7 * i) := by
    rw [pow_add, pow_mul]; exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) i)
  have c : 4 + 7 * i ≤ ack 4 1 := by
    rw [ack_succ_succ 3 0, ack_succ_zero 3, ack_three, ack_three]; omega
  refine a.trans ((p _).trans ((polynomialEqMatrix 3 c).trans ?_))
  rw [← ack_succ_succ 3 1]
  exact ((ack_succ_right_le_ack_succ_left 4 1).trans (ack_succ_right_le_ack_succ_left 5 0)).trans (ack_le_ack (by omega) R.zero_le)
theorem ltAckRightAck_2 (h : 6 ≤ m) (b : i ≤ 9000) : Le (m + 1) 3 (casesZero^[i] (B m)) := fun R => by
  have u := powLeAck_11 h b R
  have v := (lt_ack_right (m + 1) R).le
  have w : 3 ≤ ack (m + 1) R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  rw [powLeAck_3, B, ← Function.iterate_mul]
  exact (ackBound_14 ..).trans (polynomialEqMatrix _ ((by omega : _ ≤ R + 9 * 99 ^ i * 1).trans (sNeMass (by omega) w v u (by omega))))
theorem monotoneIterateOfIdLeLtAckRight_4 (h : 6 ≤ m) (b : i ≤ 9000) : Le (m + 1) 5 (PureShimuraBounds.mvPolynomialPolynomial (casesZero^[i] (B m))) := fun R => by
  have t := ltAckRightAck_2 h b R
  have k := fun {a b} => Function.monotone_iterate_of_id_le (fun x => (lt_ack_right (m + 1) x).le) (a := a) (b := b)
  have u := (powLeAck_11 h b R).trans (k (by decide : 1 ≤ 3) R)
  have w : 3 ≤ (ack (m + 1))^[3] R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  unfold PureShimuraBounds.mvPolynomialPolynomial
  generalize casesZero^[i] (B m) R = y at t
  rw [powLeAck_3, B, ← Function.iterate_mul, ← Function.iterate_mul, ← mul_assoc]
  exact (ackBound_14 ..).trans (polynomialEqMatrix _ (sNeMass (by omega) w (k (by decide : 0 ≤ 3) R) u t))
theorem frameInProof.framePowBound (M : MonoFamIsClosedIInterData X) (k : ℕ) (h : submoduleCompletion (B m) → X (casesZero^[k] (PureShimuraBounds.mvPolynomialPolynomial (casesZero^[i] (B m))))) (a : 6 ≤ m := by decide) (b : i ≤ 9000 := by decide) :
    frameInProof (m + 1) k X := fun _ _ l => M _ _ (powBoundInProof_27 (submoduleCompletion_5 (submoduleCompletion_4 (submoduleCompletion_7 a) i)) ((monotoneIterateOfIdLeLtAckRight_4 a b).B.trans l) k) (h (submoduleCompletion_7 a))
theorem powLeAck (a : 6 ≤ m) (b : i ≤ 9000) (R : ℕ) (h : ContainsSpecialLinearImpl R) : casesZero^[i] (B m) R ≤ ack (m + 2) R := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (by decide : 3 ≤ 65536) h)
  refine (ltAckRightAck_2 a b _).trans ?_
  rw [ack_succ_succ (m + 1) (r + 2), ack_succ_succ (m + 1) (r + 1), ack_succ_succ (m + 1) r]
  exact polynomialEqMatrix _ (polynomialEqMatrix _ (polynomialEqMatrix _ (le_trans (by omega) (add_lt_ack (m + 1 + 1) r).le)))
theorem frameInProof.frameIterateAddApply (M : MonoFamIsClosedIInterData X) (k j : ℕ) (T : Sc → Sc) (e : ∀ G, T G = casesZero^[k] (PureShimuraBounds.mvPolynomialPolynomial (casesZero^[j] G)))
    (h : ∀ F, submoduleCompletion F → B m ≤ F → X (T (casesZero^[i] F))) (a : 6 ≤ m := by decide) (b : j + i ≤ 9000 := by decide) : frameInProof (m + 1) k X :=
  .framePowBound M k (fun g => by rw [Function.iterate_add_apply, ← e]; exact h _ g le_rfl) a b
theorem frameInProof.frameSubmoduleCompletion (h : ∀ F G, submoduleCompletion F → B m ≤ F → (∀ R, PureShimuraBounds.mvPolynomialPolynomial (casesZero (casesZero^[i] F)) R ≤ G R) → X G) (a : 6 ≤ m := by decide)
    (b : i + 1 ≤ 9000 := by decide) : frameInProof (m + 1) 0 X := fun G _ l =>
  h _ G (submoduleCompletion_7 a) le_rfl (by have := (monotoneIterateOfIdLeLtAckRight_4 a b).B.trans l; rwa [Function.iterate_succ_apply'] at this)
theorem subfieldSubmoduleCompletion_2 (h : frameInProof m i GeneralTypeCardCondition) (a : 6 ≤ m ∧ m ≤ 11 := by decide) (b : i ≤ 9000 := by decide) : GeneralTypeCardCondition subfieldInProof_4 :=
  (h _ (submoduleCompletion_7 a.1) le_rfl).imp fun _ n => explicitInequalities_6 n fun R r => (powLeAck a.1 b R r).trans (ack_mono_left R (by omega))
theorem containsSpecialLinearAck (e : F = B m) (i : ℕ) (a : 6 ≤ m ∧ m ≤ 16 := by decide) (b : i ≤ 9000 := by decide) (R : ℕ) (r : ContainsSpecialLinearImpl R) :
    casesZero^[i] F R ≤ ack 18 R := e ▸ (powLeAck a.1 b R r).trans (ack_mono_left R (by omega))
theorem powBoundInProof_12 (G : Sc) : casesZero^[5] G = casesZero (casesZero (casesZero (casesZero (casesZero G)))) := by rw [Function.iterate_succ_apply', i4Impl]
theorem powDivisibility (G : Sc) : casesZero^[6] G = casesZero (casesZero (casesZero (casesZero (casesZero (casesZero G))))) := by rw [Function.iterate_succ_apply', powBoundInProof_12]
def SubmoduleCompletionIterateCondition (k : ℕ) (F : Sc) : Prop := ∀ R, A k R ≤ F R
theorem isLocalizationLift {k : ℕ} (g : submoduleCompletion F) (h : k ≤ 9 := by decide) : SubmoduleCompletionIterateCondition k F := fun R => (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe h).trans (g.le R)
theorem iterateInProof {k : ℕ} (g : submoduleCompletion F) (h : k ≤ 882 := by decide) : SubmoduleCompletionIterateCondition k (casesZero F) := fun R =>
  (((polynomialEqMatrix 6).iterate k) (idLeG g R)).trans (casesZero_4 g h)
end PureShimuraBounds.J
