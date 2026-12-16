import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree

set_option autoImplicit false
namespace PureShimuraBounds.J
abbrev Sc := ℕ → ℕ
def B (m : ℕ) : Sc := (ack m)^[9]
def frameInProof (m i : ℕ) (X : Sc → Prop) : Prop := ∀ F, submoduleCompletion F → B m ≤ F → X (casesZero^[i] F)
def MonoFamIsClosedIInterData (X : Sc → Prop) : Prop := ∀ F G, (∀ R, F R ≤ G R) → X F → X G
variable {m m' i i' : ℕ} {F G : Sc} {X : Sc → Prop}

theorem idLeG (g : submoduleCompletion F) (R : ℕ) : R ≤ F R := (ValInvImpTheory.powIdentity_2 le_rfl).trans (g.le R)
theorem ackBound_7 (g : submoduleCompletion F) {a b : ℕ} (h : a ≤ b) (R : ℕ) : F^[a] R ≤ F^[b] R := Function.monotone_iterate_of_id_le (idLeG g) h R
theorem sBound_6 (g : submoduleCompletion F) (R : ℕ) : F R ≤ casesZero F R := ackBound_7 g (a := 1) (by decide) R
theorem submoduleCompletion_2 (g : submoduleCompletion F) : submoduleCompletion (casesZero F) := ⟨g.mono.iterate _, fun R => (g.le R).trans (sBound_6 g R)⟩
theorem submoduleCompletion_4 (g : submoduleCompletion F) (i : ℕ) : submoduleCompletion (casesZero^[i] F) := by
  induction i with
  | zero => exact g
  | succ i h => rw [Function.iterate_succ_apply']; exact submoduleCompletion_2 h
theorem xLePow_2 (g : submoduleCompletion F) (i : ℕ) : F ≤ casesZero^[i] F := by
  induction i with
  | zero => exact le_rfl
  | succ i h => rw [Function.iterate_succ_apply']; exact fun R => (h R).trans (sBound_6 (submoduleCompletion_4 g i) R)
theorem aIdentity (g : submoduleCompletion F) (R : ℕ) : 1 ≤ F R := ((ack_pos 6 _).trans_eq (ValInvImpTheory.addEqAck (j := 8)).symm).trans_le (g.le R)
theorem ackBoundAIdentityLe (g : submoduleCompletion F) (R : ℕ) : F R ≤ mvPolynomialPolynomial F R := ackBound_7 g (a := 1) (aIdentity g R) R
theorem submoduleCompletion_5 (g : submoduleCompletion F) : submoduleCompletion (mvPolynomialPolynomial F) :=
  ⟨fun _ _ h => (ackBound_7 g (g.mono h) _).trans (g.mono.iterate _ h), fun R => (g.le R).trans (ackBoundAIdentityLe g R)⟩
theorem polynomialEqMatrix (m : ℕ) : Monotone (ack m) := ack_mono_right m
theorem mulBoundInProof_91 (h : m ≤ m') : B m ≤ B m' := (polynomialEqMatrix m).iterate_le_of_le (fun R => ack_mono_left R h) 9
theorem submoduleCompletion_7 (h : 6 ≤ m) : submoduleCompletion (B m) := ⟨(polynomialEqMatrix m).iterate _, mulBoundInProof_91 h⟩
theorem ackBound_30 (m R : ℕ) : ack m R ≤ B m R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right m x).le) (by decide : 1 ≤ 9) R

theorem frameInProof.at (h : frameInProof m i X) (g : submoduleCompletion F) (l : B m' ≤ F) (i' : ℕ) (a : m ≤ m' := by decide) (b : i ≤ i' := by decide) : X (casesZero^[i'] F) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le b
  rw [Function.iterate_add_apply]
  exact h _ (submoduleCompletion_4 g k) (((mulBoundInProof_91 a).trans l).trans (xLePow_2 g k))
theorem frameInProof.starIdentity_4 (k : ℕ) (h : ∀ F, submoduleCompletion F → B m ≤ F → X (casesZero^[k] (casesZero^[i] F))) : frameInProof m (k + i) X := fun F g l => by
  rw [Function.iterate_add_apply]; exact h F g l
theorem frameInProof.intermediateFieldBound (h : ∀ F, submoduleCompletion F → B m ≤ F → X (casesZero (casesZero^[i] F))) : frameInProof m (1 + i) X := .starIdentity_4 1 h
theorem frameInProof.valuationBound_18 (h : ∀ F, submoduleCompletion F → B m ≤ F → X (casesZero (casesZero (casesZero^[i] F)))) : frameInProof m (2 + i) X := .starIdentity_4 2 h
theorem frameInProof.s3Impl (h : ∀ F, submoduleCompletion F → B m ≤ F → X (casesZero (casesZero (casesZero (casesZero^[i] F))))) : frameInProof m (3 + i) X := .starIdentity_4 3 fun F g l => by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]; exact h F g l

theorem ackBound_14 (m c R : ℕ) : (ack m)^[c] R ≤ ack (m + 1) (R + c) := by
  induction c with
  | zero => exact (lt_ack_right _ _).le
  | succ c h => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact polynomialEqMatrix m h
theorem powLeAck_3 (F : Sc) (i : ℕ) : casesZero^[i] F = F^[99 ^ i] := by
  induction i with
  | zero => rfl
  | succ i h => rw [Function.iterate_succ_apply', h, casesZero, pow_succ, Function.iterate_mul]
theorem powLeAck_2 (h : 6 ≤ m) (b : i ≤ 999) (R : ℕ) : 9 * 99 ^ i ≤ ack (m + 1) R := by
  have p : ∀ x, 2 ^ x ≤ ack 3 x := fun x => by have := Nat.two_pow_pos x; rw [ack_three, pow_add]; omega
  have a : 9 * 99 ^ i ≤ 2 ^ (4 + 7 * i) := by
    rw [pow_add, pow_mul]; exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) i)
  have c : 4 + 7 * i ≤ ack 4 1 := by
    rw [ack_succ_succ 3 0, ack_succ_zero 3, ack_three, ack_three]; omega
  refine a.trans ((p _).trans ((polynomialEqMatrix 3 c).trans ?_))
  rw [← ack_succ_succ 3 1]
  exact ((ack_succ_right_le_ack_succ_left 4 1).trans (ack_succ_right_le_ack_succ_left 5 0)).trans (ack_le_ack (by omega) R.zero_le)
theorem sNeMass (h : 6 ≤ m) {x a b c : ℕ} (p : 3 ≤ x) (ha : a ≤ x) (hb : b ≤ x) (hc : c ≤ x) : a + b * c ≤ ack m x := by
  have := Nat.mul_le_mul hb hc
  have e : x ^ 3 ≤ ack m x := (Nat.pow_le_pow_right (by omega) p).trans ((ValInvImpTheory.mulEqDiagonal x).trans (ack_mono_left x h))
  nlinarith
def Le (m j : ℕ) (F : Sc) : Prop := ∀ R, F R ≤ (ack m)^[j] R
theorem ltAckRightAck (h : 6 ≤ m) (b : i ≤ 999) : Le (m + 1) 3 (casesZero^[i] (B m)) := fun R => by
  have u := powLeAck_2 h b R
  have v := (lt_ack_right (m + 1) R).le
  have w : 3 ≤ ack (m + 1) R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  rw [powLeAck_3, B, ← Function.iterate_mul]
  exact (ackBound_14 ..).trans (polynomialEqMatrix _ ((by omega : _ ≤ R + 9 * 99 ^ i * 1).trans (sNeMass (by omega) w v u (by omega))))
theorem monotoneIterateOfIdLeLtAckRight_3 (h : 6 ≤ m) (b : i ≤ 999) : Le (m + 1) 5 (mvPolynomialPolynomial (casesZero^[i] (B m))) := fun R => by
  have t := ltAckRightAck h b R
  have k := fun {a b} => Function.monotone_iterate_of_id_le (fun x => (lt_ack_right (m + 1) x).le) (a := a) (b := b)
  have u := (powLeAck_2 h b R).trans (k (by decide : 1 ≤ 3) R)
  have w : 3 ≤ (ack (m + 1))^[3] R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  unfold mvPolynomialPolynomial
  generalize casesZero^[i] (B m) R = y at t
  rw [powLeAck_3, B, ← Function.iterate_mul, ← Function.iterate_mul, ← mul_assoc]
  exact (ackBound_14 ..).trans (polynomialEqMatrix _ (sNeMass (by omega) w (k (by decide : 0 ≤ 3) R) u t))
theorem Le.B {j} (h : Le m j F) (a : j ≤ 9 := by decide) : F ≤ B m := fun R =>
  (h R).trans (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right m x).le) a R)
theorem powBoundInProof_27 (g : submoduleCompletion F) (h : F ≤ G) (k : ℕ) : casesZero^[k] F ≤ casesZero^[k] G := by
  rw [powLeAck_3, powLeAck_3]; exact g.mono.iterate_le_of_le h _
theorem frameInProof.mvPolynomialPolynomial (M : MonoFamIsClosedIInterData X) (k : ℕ) (h : submoduleCompletion (B m) → X (casesZero^[k] (mvPolynomialPolynomial (casesZero^[i] (B m))))) (a : 6 ≤ m := by decide) (b : i ≤ 999 := by decide) :
    frameInProof (m + 1) k X := fun _ _ l => M _ _ (powBoundInProof_27 (submoduleCompletion_5 (submoduleCompletion_4 (submoduleCompletion_7 a) i)) ((monotoneIterateOfIdLeLtAckRight_3 a b).B.trans l) k) (h (submoduleCompletion_7 a))
theorem fin (a : 6 ≤ m) (b : i ≤ 999) (R : ℕ) (h : ContainsSpecialLinearImpl R) : casesZero^[i] (B m) R ≤ ack (m + 2) R := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (by decide : 3 ≤ 65536) h)
  refine (ltAckRightAck a b _).trans ?_
  rw [ack_succ_succ (m + 1) (r + 2), ack_succ_succ (m + 1) (r + 1), ack_succ_succ (m + 1) r]
  exact polynomialEqMatrix _ (polynomialEqMatrix _ (polynomialEqMatrix _ (le_trans (by omega) (add_lt_ack (m + 1 + 1) r).le)))
end PureShimuraBounds.J
