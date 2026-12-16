import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.BoundedComplexityLifts.FiniteDimensionalFinrankCondition
set_option autoImplicit false
open IntermediateField FunctionFieldHeights GrpAlgebraicClosureTheory EquationIffNonsingularOfEventuallyTheory EffectiveEliminationInputs.EffectiveForm
open Fintype (card)
open MvPolynomial (aeval)
open scoped Classical
noncomputable section
namespace GrpLeadingCoeffNeZeroTheory

theorem powIff_9 (x : ℕ) : A 0 x = EffectiveElimination.T 99 x := by with_unfolding_all exact congrFun (rfl : A 0 = fun x => EffectiveElimination.T 99 x) x
theorem addEqPow_8 (j x : ℕ) : A (j + 1) x = (A j)^[x + 99] x := by
  with_unfolding_all exact congrFun (rfl : A (j + 1) = fun x => (A j)^[x + 99] x) x
theorem powBoundInProof_27 {G : ℕ → ℕ} (m : Monotone G) (l : ∀ x, x ≤ G x) {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : G^[a] x ≤ G^[b] y :=
  (m.iterate a h').trans (Function.monotone_iterate_of_id_le (fun x => l x) h y)
theorem monotoneBound (j : ℕ) : Monotone (A j) ∧ ∀ x, x ≤ A j x := by
  induction j with
  | zero => exact ⟨fun _ _ h => by rw [powIff_9, powIff_9]; exact EffectiveElimination.unfoldContainsSpecialLinearLe le_rfl h, fun x => by rw [powIff_9]; exact EffectiveElimination.xBound_2 99 x⟩
  | succ j ih => exact ⟨fun _ _ h => by rw [addEqPow_8, addEqPow_8]; exact powBoundInProof_27 ih.1 ih.2 (Nat.add_le_add_right h _) h,
      fun x => by rw [addEqPow_8]; exact powBoundInProof_27 ih.1 ih.2 (Nat.zero_le _) le_rfl⟩
theorem monotoneInProof_5 (j : ℕ) : Monotone (A j) := (monotoneBound j).1
theorem rBound_3 (j x : ℕ) : x ≤ A j x := (monotoneBound j).2 x
theorem powBoundInProof_22 (j : ℕ) {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : (A j)^[a] x ≤ (A j)^[b] y := powBoundInProof_27 (monotoneInProof_5 j) (rBound_3 j) h h'
theorem xLePow_2 (j a x : ℕ) : x ≤ (A j)^[a] x := powBoundInProof_22 j (Nat.zero_le a) le_rfl
theorem ackBound_7 (j : ℕ) {n x y : ℕ} (h : n ≤ y + 99) (h' : x ≤ y) : (A j)^[n] x ≤ A (j + 1) y :=
  (powBoundInProof_22 j h h').trans_eq (addEqPow_8 j y).symm
theorem powBoundInProof_5 {j j' x x' : ℕ} (h : j ≤ j') (h' : x ≤ x') : A j x ≤ A j' x' :=
  (monotoneInProof_5 j h').trans (monotone_nat_of_le_succ (f := fun j => A j x') (fun j => ackBound_7 j (n := 1) (by omega) le_rfl) h)
theorem transEqPowIff {k x y : ℕ} (j : ℕ) (h : k ≤ 99 := by omega) (h' : x ≤ y := by omega) : EffectiveElimination.T k x ≤ A j y :=
  ((EffectiveElimination.unfoldContainsSpecialLinearLe h h').trans_eq (powIff_9 y).symm).trans (powBoundInProof_5 (Nat.zero_le j) le_rfl)
theorem powBoundInProof_347 {i j a x y : ℕ} (h : i ≤ j) (h' : x ≤ y) : (A i)^[a] x ≤ (A j)^[a] y := by
  induction a with
  | zero => exact h'
  | succ a ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact powBoundInProof_5 h ih
theorem up {i j n a x : ℕ} (h : a ≤ (A j)^[n] x) (e : i ≤ j := by omega) : A i a ≤ (A j)^[n + 1] x := by
  rw [Function.iterate_succ_apply']; exact powBoundInProof_5 e h
theorem submoduleSubfield {i i' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (h : x ≤ y := by omega) : A i (A i' x) ≤ A (j + 1) y :=
  (up (up (n := 0) h e') e).trans (ackBound_7 j (by omega) le_rfl)
theorem eIInProof {i i' i'' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (e'' : i'' ≤ j := by omega)
    (h : x ≤ y := by omega) : A i (A i' (A i'' x)) ≤ A (j + 1) y :=
  (up (up (up (n := 0) h e'') e') e).trans (ackBound_7 j (by omega) le_rfl)
theorem powBoundUnfold (j x : ℕ) : x + 65536 ≤ A j x := transEqPowIff (k := 0) (x := x) j
theorem matrixMembership_3 {a x : ℕ} (j k : ℕ) (h : EffectiveElimination.Le k (EffectiveElimination.T 0 x) a) (hk : k ≤ 99 := by omega) : a ≤ A j x :=
  (EffectiveElimination.cMFieldProperties (n := k) k 0 h).trans (transEqPowIff j)

variable {g g' : ℕ}
theorem xLePow {σ : Type} {P : MvPolynomial σ ℤ} (e : g ≤ g') (h : Bounded g P) : Bounded g' P :=
  ⟨h.1.trans e, h.2.trans (Nat.pow_le_pow_right two_pos e)⟩
theorem monotoneInProof_8 {σ K : Type} [CommRing K] {t : σ → K} (e : g ≤ g') : Exceptional g t → Exceptional g' t :=
  fun ⟨H, a, b, c⟩ => ⟨H, a, xLePow e b, c⟩
theorem matrixInProof_2.mono {a : AlgebraicNumbersImpl} (h : matrixInProof_2 g a) (e : g ≤ g') : matrixInProof_2 g' a := monotoneInProof_8 e h
theorem matrixInProof_2.zModIff {a : AlgebraicNumbersImpl} (h : matrixInProof_2 g a) : a ∈ intermediateFieldAlgebraicNumbers_2 g := subset_adjoin _ _ h
theorem adjoinMonoLe (e : g ≤ g') : intermediateFieldAlgebraicNumbers_2 g ≤ intermediateFieldAlgebraicNumbers_2 g' := adjoin.mono _ _ _ fun _ h => matrixInProof_2.mono h e
theorem TotalDegreeCondition.mono {Ω τ : Type} [Field Ω] [Fintype τ] {y : τ → Ω} {u : Ω} (h : TotalDegreeCondition y g u) (e : g ≤ g') : TotalDegreeCondition y g' u :=
  ⟨h.1.trans e, monotoneInProof_8 e h.2⟩
theorem proveClosedDistanceConstraintsIff {Ω : Type} [Field Ω] [Algebra AlgebraicNumbersImpl Ω] {s : Set Ω} {u : Ω} : u ∈ proveClosedDistanceConstraints s ↔ IsAlgebraic (adjoin AlgebraicNumbersImpl s) u :=
  mem_algebraicClosure_iff (F := adjoin AlgebraicNumbersImpl s)
section
end
end GrpLeadingCoeffNeZeroTheory
