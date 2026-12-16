import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.BoundedComplexityLifts.IWithUnfoldingAll
import P.PureShimuraVarieties.RootsAndWeights.OutParamNoIndex
set_option autoImplicit false
namespace BoundedComplexity

def A (j : ℕ) : ℕ → ℕ := GrpLeadingCoeffNeZeroTheory.A (j + 5)
def U (c x : ℕ) : ℕ := (GrpLeadingCoeffNeZeroTheory.A 3)^[c] x
theorem addEqPow_8 (j x : ℕ) : A (j + 1) x = (A j)^[x + 99] x := GrpLeadingCoeffNeZeroTheory.addEqPow_8 (j + 5) x
theorem monotoneInProof_5 (j : ℕ) : Monotone (A j) := GrpLeadingCoeffNeZeroTheory.monotoneInProof_5 _
theorem rBound_3 (j x : ℕ) : x ≤ A j x := GrpLeadingCoeffNeZeroTheory.rBound_3 _ x
theorem powBoundInProof_22 (j : ℕ) {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : (A j)^[a] x ≤ (A j)^[b] y := GrpLeadingCoeffNeZeroTheory.powBoundInProof_22 _ h h'
theorem xLePow_2 (j a x : ℕ) : x ≤ (A j)^[a] x := GrpLeadingCoeffNeZeroTheory.xLePow_2 _ a x
theorem ackBound_7 (j : ℕ) {n x y : ℕ} (h : n ≤ y + 99) (h' : x ≤ y) : (A j)^[n] x ≤ A (j + 1) y := GrpLeadingCoeffNeZeroTheory.ackBound_7 (j + 5) h h'
theorem powBoundInProof_1841 {j j' x x' : ℕ} (h : j ≤ j' + 5 := by omega) (h' : x ≤ x' := by omega) : GrpLeadingCoeffNeZeroTheory.A j x ≤ A j' x' := GrpLeadingCoeffNeZeroTheory.powBoundInProof_5 h h'
theorem powBoundInProof_5 {j j' x x' : ℕ} (h : j ≤ j') (h' : x ≤ x') : A j x ≤ A j' x' := GrpLeadingCoeffNeZeroTheory.powBoundInProof_5 (by omega) h'
theorem transEqPowIff {k x y : ℕ} (j : ℕ) (h : k ≤ 99 := by omega) (h' : x ≤ y := by omega) : EffectiveElimination.T k x ≤ A j y := GrpLeadingCoeffNeZeroTheory.transEqPowIff _ h h'
theorem powBoundInProof_347 {i j a x y : ℕ} (h : i ≤ j) (h' : x ≤ y) : (A i)^[a] x ≤ (A j)^[a] y := GrpLeadingCoeffNeZeroTheory.powBoundInProof_347 (by omega) h'
theorem up {i j n a x : ℕ} (h : a ≤ (A j)^[n] x) (e : i ≤ j := by omega) : A i a ≤ (A j)^[n + 1] x := GrpLeadingCoeffNeZeroTheory.up h (by omega)
theorem submoduleSubfield {i i' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (h : x ≤ y := by omega) : A i (A i' x) ≤ A (j + 1) y :=
  (up (up (n := 0) h e') e).trans (ackBound_7 j (by omega) le_rfl)
theorem eIInProof {i i' i'' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (e'' : i'' ≤ j := by omega)
    (h : x ≤ y := by omega) : A i (A i' (A i'' x)) ≤ A (j + 1) y :=
  (up (up (up (n := 0) h e'') e') e).trans (ackBound_7 j (by omega) le_rfl)
theorem powBoundUnfold (j x : ℕ) : x + 65536 ≤ A j x := GrpLeadingCoeffNeZeroTheory.powBoundUnfold _ x
theorem matrixMembership_3 {a x : ℕ} (j k : ℕ) (h : EffectiveElimination.Le k (EffectiveElimination.T 0 x) a) (hk : k ≤ 99 := by omega) : a ≤ A j x := GrpLeadingCoeffNeZeroTheory.matrixMembership_3 _ k h hk
theorem xIdentity_71 (x : ℕ) : U 0 x = x := rfl
theorem monotoneLe {c c' x x' : ℕ} (h : c ≤ c' := by omega) (h' : x ≤ x' := by omega) : U c x ≤ U c' x' := GrpLeadingCoeffNeZeroTheory.powBoundInProof_22 3 h h'
theorem xBound_3 (c x : ℕ) : x ≤ U c x := GrpLeadingCoeffNeZeroTheory.xLePow_2 3 c x
theorem addIdentity_141 (a b x : ℕ) : U a (U b x) = U (a + b) x := (Function.iterate_add_apply _ a b x).symm
theorem matrixInProof_45 {a b c x y : ℕ} (h : y ≤ U b x) (e : a + b ≤ c := by omega) : U a y ≤ U c x :=
  (monotoneLe le_rfl h).trans ((addIdentity_141 a b x).trans_le (monotoneLe e le_rfl))
theorem leRfl_22 {j c x y : ℕ} (h : y ≤ U c x) (e : j ≤ 3 := by omega) : GrpLeadingCoeffNeZeroTheory.A j y ≤ U (c + 1) x := GrpLeadingCoeffNeZeroTheory.up h e
theorem leRflLeRfl {k c x y : ℕ} (h : y ≤ U c x) (e : k ≤ 99 := by omega) : EffectiveElimination.T k y ≤ U (c + 1) x := (GrpLeadingCoeffNeZeroTheory.transEqPowIff 3 e le_rfl).trans (leRfl_22 h)
theorem mulLeAdd_6 {a x : ℕ} (c k : ℕ) (h : EffectiveElimination.Le k (EffectiveElimination.T 0 (U c x)) a) (hk : k ≤ 99 := by omega) : a ≤ U (c + 1) x :=
  (GrpLeadingCoeffNeZeroTheory.matrixMembership_3 3 k h hk).trans (leRfl_22 le_rfl)
theorem addBound_56 (c x : ℕ) : x + 65536 ≤ U (c + 1) x := (GrpLeadingCoeffNeZeroTheory.powBoundUnfold 3 x).trans (leRfl_22 (xBound_3 c x))
theorem powBoundInProof_1923 {c n x y : ℕ} (h : c * n ≤ y) (h' : x ≤ y) : (U c)^[n] x ≤ GrpLeadingCoeffNeZeroTheory.A 4 y :=
  (congrFun (Function.iterate_mul (GrpLeadingCoeffNeZeroTheory.A 3) c n) x).ge.trans (GrpLeadingCoeffNeZeroTheory.ackBound_7 3 (by omega) h')
theorem ackBoundRBound {c x : ℕ} (h : c ≤ 65536 := by omega) : U c x ≤ (GrpLeadingCoeffNeZeroTheory.A 4)^[2] x :=
  have := GrpLeadingCoeffNeZeroTheory.powBoundUnfold 4 x
  GrpLeadingCoeffNeZeroTheory.ackBound_7 3 (by omega) (GrpLeadingCoeffNeZeroTheory.rBound_3 4 x)
theorem ackBoundPowBound {n x y : ℕ} (j : ℕ) (h : n ≤ 99 := by omega) (h' : x ≤ y := by omega) : (GrpLeadingCoeffNeZeroTheory.A 4)^[n] x ≤ A j y :=
  (GrpLeadingCoeffNeZeroTheory.ackBound_7 4 (by omega) h').trans (GrpLeadingCoeffNeZeroTheory.powBoundInProof_5 (by omega) le_rfl)
theorem ackIdentityAck {c x y : ℕ} (j : ℕ) (h : c ≤ 65536 := by omega) (h' : x ≤ y := by omega) : U c x ≤ A j y := (ackBoundRBound h).trans (ackBoundPowBound j (by omega) h')
theorem ackIdentity (m n : ℕ) : ack (m + 1) n = (ack m)^[n + 1] 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [ack_succ_succ, ih, Function.iterate_succ_apply' _ (n + 1)]
theorem ackBound_28 (j x : ℕ) : ack (j + 3) x ≤ GrpLeadingCoeffNeZeroTheory.A j x := by
  induction j generalizing x with
  | zero =>
    rw [zero_add, ack_three]
    exact (Nat.sub_le _ _).trans ((Nat.pow_le_pow_right two_pos (by omega : x + 3 ≤ x + 65536)).trans (GrpLeadingCoeffNeZeroTheory.transEqPowIff (k := 1) 0))
  | succ j ih =>
    rw [add_right_comm, ackIdentity, GrpLeadingCoeffNeZeroTheory.addEqPow_8]
    have := GrpLeadingCoeffNeZeroTheory.powBoundUnfold j x
    exact ((GrpLeadingCoeffNeZeroTheory.monotoneInProof_5 j).le_iterate_of_le ih _ 1).trans ((GrpLeadingCoeffNeZeroTheory.powBoundInProof_22 j le_rfl (by omega : 1 ≤ GrpLeadingCoeffNeZeroTheory.A j x)).trans
      (GrpLeadingCoeffNeZeroTheory.powBoundInProof_22 j (a := x + 1 + 1) (by omega) le_rfl))
theorem addBound_171 {k c x y : ℕ} (h : y ≤ U c x) : PureShimuraBounds.A k y ≤ U (k + c) x :=
  ((GrpLeadingCoeffNeZeroTheory.monotoneInProof_5 3).le_iterate_of_le (ackBound_28 3) k y).trans (matrixInProof_45 h le_rfl)
theorem grImpl (j : ℕ) : PureShimuraBounds.submoduleCompletion (A j) := ⟨monotoneInProof_5 j, fun R => (addBound_171 (c := 0) le_rfl).trans (ackIdentityAck j)⟩
attribute [irreducible] A U
end BoundedComplexity
