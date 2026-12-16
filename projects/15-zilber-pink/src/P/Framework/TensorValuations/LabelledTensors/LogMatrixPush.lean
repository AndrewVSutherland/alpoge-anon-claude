module

public import P.Framework.TensorValuations.LabelledTensors.OneNeZero
public import Q.WittVectorsAndTensors.TensorValuationMetrics.SubMove

@[expose] public section

open Finset

namespace ArithmeticProofFramework.PointImpl

set_option linter.unusedSectionVars false

variable {P V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [Fintype P] [DecidableEq P] [Inhabited P] {φ : MulUnusedSectionVarsTheory.DerivationConstLinOrdCases ℚ P → ℝ}

def matrixPush (φ : MulUnusedSectionVarsTheory.DerivationConstLinOrdCases ℚ P → ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) : ℝ :=
  φ (MulUnusedSectionVarsTheory.matrixInProof_26 (push y T))

variable (h : MulUnusedSectionVarsTheory.submoduleAddSubmonoid φ) (y : V → P)
include h

theorem valueEqZero_567 : matrixPush φ y (0 : (∀ v, X v) → ℚ) = 0 := h.zero _

theorem oneLeMatrixPush {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : 1 ≤ matrixPush φ y T := by
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hT
  exact h.logBound_2 _ (fun _ => t) ht

theorem matrixPushBound {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (H : IsRationalTensorRestriction S T) :
    matrixPush φ y S ≤ matrixPush φ y T :=
  h.finrankBound (H.push y)

theorem matrixPushIdentity_2 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    matrixPush φ y (tensorKroneckerProduct S T) = matrixPush φ y S * matrixPush φ y T := by
  rw [matrixPush, matrixPush, matrixPush, ← h.mul']
  exact le_antisymm (h.intermediateFieldGt (fun _ z => (fun v => (z v).1, fun v => (z v).2)) fun _ => rfl)
    (h.intermediateFieldGt (fun _ w v => (w.1 v, w.2 v)) fun _ => rfl)

theorem matrixPushIdentity (T : (∀ v, X v) → ℚ) (n : ℕ) : matrixPush φ y (tensorPower n T) = matrixPush φ y T ^ n := by
  rw [matrixPush, matrixPush, ← h.pow]
  exact le_antisymm (h.intermediateFieldGt (fun _ z i v => z v i) fun _ => rfl)
    (h.intermediateFieldGt (fun _ w v i => w i v) fun _ => rfl)

theorem matrixPushBound_2 {ι : Type} (s : Finset ι) (W : ι → (∀ v, X v) → ℚ) :
    matrixPush φ y (∑ i ∈ s, W i) ≤ ∑ i ∈ s, matrixPush φ y (W i) := by
  have : push y (∑ i ∈ s, W i) = ∑ i ∈ s, push y (W i) :=
    funext fun z => by simp [push, Finset.sum_apply]
  rw [matrixPush, this]
  exact h.mprInProof s _

omit y in
theorem matrixPushIdentity_3 {V' : Type} [Fintype V'] [DecidableEq V'] (f : V → V') (T : (∀ v, X v) → ℚ)
    (y : V' → P) : matrixPush φ y (push f T) = matrixPush φ (y ∘ f) T :=
  le_antisymm (h.intermediateFieldGt (fun _ z v => z (f v) v) fun _ => rfl) (h.intermediateFieldGt (fun _ w _ => w) fun _ => rfl)

theorem matrixPushLeMax [Nonempty V] {S T : (∀ v, X v) → ℚ} (hS : S ≠ 0) :
    matrixPush φ y (S + T) ≤
      max (matrixPush φ y S) (matrixPush φ y T) *
        matrixPush φ y (equalityTensor (A := Bool) (univ : Finset V)) := by
  set m := max (matrixPush φ y S) (matrixPush φ y T)
  set u := matrixPush φ y (equalityTensor (A := Bool) (univ : Finset V))
  have hm : 1 ≤ m := (oneLeMatrixPush h y hS).trans (le_max_left _ _)
  have hu : 1 ≤ u := oneLeMatrixPush h y (neIffArbitrary _)
  refine MulUnusedSectionVarsTheory.aNonpos (C := 1) 1 (mul_pos (by linarith) (by linarith)) fun n => ?_
  obtain ⟨W, hW, hres⟩ := addEqRange_3 S T n
  rw [← matrixPushIdentity h y, hW]
  refine (matrixPushBound_2 h y _ _).trans <| (sum_le_card_nsmul _ _ ((m * u) ^ n) fun k hk => ?_).trans
    (le_of_eq (by rw [card_range, nsmul_eq_mul]; push_cast; ring))
  refine (matrixPushBound h y (hres k)).trans ?_
  rw [matrixPushIdentity_2 h, matrixPushIdentity_2 h, matrixPushIdentity h, matrixPushIdentity h]
  have h1 : matrixPush φ y (equalityTensor (A := powersetCard k (univ : Finset (Fin n))) univ) ≤ u ^ n :=
    (matrixPushBound h y (embeddingNonemptyOfCardLe (B := Fin n → Bool) univ
      (by simp [Nat.choose_le_two_pow])).finrankBound).trans
      ((matrixPushBound h y (ofIsomorphicEquiv_3 (A := Bool) univ n).2.finrankBound).trans (matrixPushIdentity h y _ n).le)
  have hT0Impl : 0 ≤ matrixPush φ y T := h.valueNonneg_3 _
  have hS0 : 0 ≤ matrixPush φ y S := h.valueNonneg_3 _
  have h2 : matrixPush φ y S ^ k * matrixPush φ y T ^ (n - k) ≤ m ^ k * m ^ (n - k) :=
    mul_le_mul (pow_le_pow_left₀ hS0 (le_max_left _ _) k)
      (pow_le_pow_left₀ hT0Impl (le_max_right _ _) _) (pow_nonneg hT0Impl _)
      (pow_nonneg (zero_le_one.trans hm) _)
  refine (mul_le_mul h1 h2 (mul_nonneg (pow_nonneg hS0 _) (pow_nonneg hT0Impl _))
    (pow_nonneg (zero_le_one.trans hu) _)).trans (le_of_eq ?_)
  rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.1 (mem_range.1 hk)), mul_pow, mul_comm]

theorem logEqZero_9 (T : (∀ v, X v) → ℚ) (hy : ∀ u v, y u = y v) :
    Real.log (matrixPush φ y T) = 0 := by
  obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
    exacts [⟨default, fun u => hV.elim u⟩, ⟨y v, fun u => hy u v⟩]
  rcases eq_or_ne T 0 with rfl | hT
  · rw [valueEqZero_567 h, Real.log_zero]
  have : push y T = fun z => T (z p) := funext fun z => by simp only [push, hp]
  refine (congrArg Real.log (le_antisymm ?_ (oneLeMatrixPush h y hT))).trans Real.log_one
  rw [matrixPush, this]
  exact h.logHeightLeFinrank_4 p T

omit y in
noncomputable def logMatrixPush : TensorValuation P where
  val x := Real.log (matrixPush φ x.y x.T)
  zero y := by rw [valueEqZero_567 h, Real.log_zero]
  mono S T y H hS := Real.log_le_log (one_pos.trans_le (oneLeMatrixPush h y hS)) (matrixPushBound h y H)
  mul S T y hS hT := by
    rw [matrixPushIdentity_2 h, Real.log_mul (one_pos.trans_le (oneLeMatrixPush h y hS)).ne'
      (one_pos.trans_le (oneLeMatrixPush h y hT)).ne']
  push f T y _ := by rw [matrixPushIdentity_3 h]
  add := fun {V X} _ _ _ S T y hS hT hST => by
    rcases isEmpty_or_nonempty V with hV | hV
    · simp only [logEqZero_9 h y _ fun u => hV.elim u, max_self, add_zero, le_refl]
    have h1 := one_pos.trans_le (oneLeMatrixPush h y hS)
    have h2 := one_pos.trans_le (oneLeMatrixPush h y hT)
    have h3 :=
      one_pos.trans_le (oneLeMatrixPush h y (neIffArbitrary (A := Bool) (univ : Finset V)))
    refine (Real.log_le_log (one_pos.trans_le (oneLeMatrixPush h y hST))
      (matrixPushLeMax h y hS)).trans ?_
    rw [Real.log_mul (lt_max_of_lt_left h1).ne' h3.ne']
    gcongr
    rcases max_choice (matrixPush φ y S) (matrixPush φ y T) with H | H <;> rw [H]
    exacts [le_max_left .., le_max_right ..]
  const T y hy := logEqZero_9 h y T hy

end ArithmeticProofFramework.PointImpl
