module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.EquivalenceLoc

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
variable {P H M B : Type} {X : P → Type} [Fintype P] [DecidableEq P]
  [∀ p, Fintype (X p)] [Fintype M]

omit [Fintype P] [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
def InsertUnionCondition (S : Finset P) (c : ∀ p, X p → M) (x : ∀ p, X p) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

theorem polynomialBound_32 (F : Flat) (y : P → EuclideanPlane) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M) {S : Finset P}
    (hS : S.Nonempty)    (hT : ∀ x, T x ≠ 0 → InsertUnionCondition S c x) (q : P) :
    F.val (labelledTensor (fun x => adjoinEqTop (InsertUnionCondition (insert q S) c x) * T x) y) ≤
      F.val (labelledTensor T y) +
        (sinInProof (y '' (insert q S : Finset P)) - sinInProof (y '' S)) * Real.log (Fintype.card M) := by
  classical
  rw [← rangeIdentity_20 F y, ← rangeIdentity_20 F y]
  refine (F.finrankBound (IsRationalTensorRestriction.sub' (fun v a => (a, c v a)) fun x => ?_) y).trans
    (F.polynomialBound T y S hS c hT q)
  dsimp only
  rw [adjoinEqTop, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h u hu => h u (mem_insert_of_mem hu) q (mem_insert_self q S),
    fun h u hu v hvImpl => ?_⟩ rfl rfl
  have e : ∀ w ∈ insert q S, c w (x w) = c q (x q) := fun w hw =>
    (mem_insert.1 hw).elim (fun h => h ▸ rfl) (h w)
  exact (e u hu).trans (e v hvImpl).symm

theorem polynomialBound_44 (F : Flat) (y : P → EuclideanPlane) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M)
    {S : Finset P}
    (hS : S.Nonempty) (hT : ∀ x, T x ≠ 0 → InsertUnionCondition S c x) (R : Finset P) :
    F.val (labelledTensor (fun x => adjoinEqTop (InsertUnionCondition (R ∪ S) c x) * T x) y) ≤
      F.val (labelledTensor T y) +
        (sinInProof (y '' (R ∪ S : Finset P)) - sinInProof (y '' S)) * Real.log (Fintype.card M) := by
  induction R using Finset.induction_on with
  | empty =>
    have h1 : (fun x => adjoinEqTop (InsertUnionCondition (∅ ∪ S) c x) * T x) = T := funext fun x => by
      by_cases h0 : T x = 0
      · simp [h0]
      · rw [empty_union, oneIdentity_2 (hT x h0), one_mul]
    rw [h1, empty_union, sub_self, zero_mul, add_zero]
  | @insert a R ha ih =>
    have h1 := polynomialBound_32 F y (fun x => adjoinEqTop (InsertUnionCondition (R ∪ S) c x) * T x) c
      (hS.mono subset_union_right)
      (fun x hx => equivalenceInProof (left_ne_zero_of_mul hx)) a
    have h2 : (fun x => adjoinEqTop (InsertUnionCondition (insert a (R ∪ S)) c x) * (adjoinEqTop (InsertUnionCondition (R ∪ S) c x) * T x)) =
        fun x => adjoinEqTop (InsertUnionCondition (insert a R ∪ S) c x) * T x := funext fun x => by
      rw [← mul_assoc, ← submoduleEqMul, insert_union, propextExactsEq (and_iff_left_of_imp fun h u hu v hvImpl =>
        h u (mem_insert_of_mem hu) v (mem_insert_of_mem hvImpl))]
    rw [h2, ← insert_union] at h1
    linarith

theorem polynomialBound_52 (F : Flat) (y : P → EuclideanPlane) (T : (∀ p, X p) → ℚ) (c : B → ∀ p, X p → M)
    {S S' : B → Finset P} (hS : ∀ b, (S b).Nonempty) (extInProof_4 : ∀ b, S b ⊆ S' b)
    (hT : ∀ x, T x ≠ 0 → ∀ b, InsertUnionCondition (S b) (c b) x)
    (β : Finset B) :
    F.val (labelledTensor (fun x => adjoinEqTop (∀ b ∈ β, InsertUnionCondition (S' b) (c b) x) * T x) y) ≤
      F.val (labelledTensor T y) +
        (∑ b ∈ β, (sinInProof (y '' S' b) - sinInProof (y '' S b))) * Real.log (Fintype.card M) := by
  classical
  induction β using Finset.induction_on with
  | empty => simp
  | @insert a β ha ih =>
    have h1 := polynomialBound_44 F y (fun x => adjoinEqTop (∀ b ∈ β, InsertUnionCondition (S' b) (c b) x) * T x) (c a) (hS a)
      (fun x hx => hT x (right_ne_zero_of_mul hx) a) (S' a)
    have h2 : (fun x => adjoinEqTop (InsertUnionCondition (S' a) (c a) x) *
        (adjoinEqTop (∀ b ∈ β, InsertUnionCondition (S' b) (c b) x) * T x)) =
        fun x => adjoinEqTop (∀ b ∈ insert a β, InsertUnionCondition (S' b) (c b) x) * T x := funext fun x => by
      rw [propextExactsEq (forall_mem_insert _ _ _), submoduleEqMul, mul_assoc]
    rw [union_eq_left.2 (extInProof_4 a), h2] at h1
    rw [sum_insert ha]
    linarith

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem mulIdentity_521 [Fintype H] (w : H → ℚ) {f : ∀ p, H → X p → ℚ} {c : B → ∀ p, X p → M}
    {S S' : B → Finset P} {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty) (extInProof_4 : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) (x : ∀ p, X p) :
    mvPowerSeriesDvdDiagonal w (fun p h x => f p h x * adjoinEqTop (∀ b, p ∈ S' b → c b p x = ζ b h)) x =
      adjoinEqTop (∀ b, InsertUnionCondition (S' b) (c b) x) * mvPowerSeriesDvdDiagonal w f x := by
  unfold mvPowerSeriesDvdDiagonal
  dsimp only
  rw [mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [prod_mul_distrib, prodIdentity]
  by_cases h0 : ∏ p, f p h (x p) = 0
  · simp [h0]
  have key : (∀ p b, p ∈ S' b → c b p (x p) = ζ b h) ↔ ∀ b, InsertUnionCondition (S' b) (c b) x :=
    ⟨fun H b u hu v hvImpl => (H u b hu).trans (H v b hvImpl).symm, fun H p b hp => by
      obtain ⟨u, hu⟩ := hS b
      exact (H b p hp u (extInProof_4 b hu)).trans
        (hf b u hu h (x u) (prod_ne_zero_iff.1 h0 u (mem_univ u)))⟩
  rw [propextExactsEq key]
  ring

theorem polynomialIdentity_21 [Fintype H] [Fintype B] (F : Flat) (y : P → EuclideanPlane) (w : H → ℚ)
    {f : ∀ p, H → X p → ℚ} (c : B → ∀ p, X p → M) {S S' : B → Finset P} (ζ : B → H → M)
    (hS : ∀ b, (S b).Nonempty) (extInProof_4 : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) :
    F.val (labelledTensor (mvPowerSeriesDvdDiagonal w fun p h x => f p h x * adjoinEqTop (∀ b, p ∈ S' b → c b p x = ζ b h)) y) ≤
      F.val (labelledTensor (mvPowerSeriesDvdDiagonal w f) y) +
        (∑ b, (sinInProof (y '' S' b) - sinInProof (y '' S b))) * Real.log (Fintype.card M) := by
  have h1 := polynomialBound_52 F y (mvPowerSeriesDvdDiagonal w f) c hS extInProof_4 (fun x hx b u hu v hvImpl => by
    obtain ⟨h, -, hh⟩ := exists_ne_zero_of_sum_ne_zero hx
    have hp := prod_ne_zero_iff.1 (right_ne_zero_of_mul hh)
    exact (hf b u hu h _ (hp u (mem_univ u))).trans (hf b v hvImpl h _ (hp v (mem_univ v))).symm) univ
  have h2 : (mvPowerSeriesDvdDiagonal w fun p h x => f p h x * adjoinEqTop (∀ b, p ∈ S' b → c b p x = ζ b h)) =
      fun x => adjoinEqTop (∀ b ∈ univ, InsertUnionCondition (S' b) (c b) x) * mvPowerSeriesDvdDiagonal w f x := funext fun x => by
    simp only [mem_univ, true_implies]
    exact mulIdentity_521 w hS extInProof_4 hf x
  rwa [h2]

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem valueNeZero_84 [Fintype H] {w : H → ℚ} {f : ∀ p, H → X p → ℚ}
    {c : B → ∀ p, X p → M} {S S' : B → Finset P} {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty)
    (extInProof_4 : ∀ b, S b ⊆ S' b) (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h)
    (h0 : (mvPowerSeriesDvdDiagonal w fun p h x => f p h x * adjoinEqTop (∀ b, p ∈ S' b → c b p x = ζ b h)) ≠ 0) :
    mvPowerSeriesDvdDiagonal w f ≠ 0 := by
  intro h
  refine h0 (funext fun x => ?_)
  rw [mulIdentity_521 w hS extInProof_4 hf x, h]
  simp

end ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
