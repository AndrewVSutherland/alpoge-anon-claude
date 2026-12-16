module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ReduceOrder

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PosIsBoundedTheory
variable {B A A' : Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype A']
  [DecidableEq A'] {R : Set EuclideanPlane} {G : ℝ} {F : Flat} {ψ : FamNodeData R B G}

theorem rangeIdentity_20 (F : Flat) (y : A → EuclideanPlane) : F.g y = sinInProof (Set.range y) := by
  cases isEmpty_or_nonempty A
  · rw [TensorValuation.g, F.const _ y isEmptyElim, zero_div, ← vleftEqRange,
      Subsingleton.elim y fun _ => 0, vleftEqZero]
  · rw [F.vleftIdentity, vleftEqRange]

theorem posBound_10 (ψ : FamNodeData R B G) (b : B) {pos : A → R} {pos' : A' → R}
    (h : Set.range pos ⊆ Set.range pos') :
    ψ.I b pos ≤ ψ.I b pos' := by
  obtain ⟨f, rfl⟩ := Set.range_subset_range_iff_exists_comp.1 h
  exact ψ.posBound_4 b pos' f

section
variable (hG : 0 < G) (h : ψ.StrictDerivationCondition F.toTensorValuation Subtype.val id)
include hG h

private theorem posBound_8 [Nonempty A] (b : B) (pos : A → R) (q : R) {pos' : A' → R}
    (hp : Set.range pos' ⊆ insert q (Set.range pos)) :
    ψ.I b pos' ≤ ψ.I b pos +
      (sinInProof (Subtype.val '' insert q (Set.range pos)) - sinInProof (Subtype.val '' Set.range pos)) := by
  have e : Set.range (fun o : Option A => o.elim q pos) = insert q (Set.range pos) :=
    Option.range_eq _
  have h1 := ψ.elimLePos hG (F := F.toTensorValuation.comapSubmodule Subtype.val) (fun T y => h T y) b pos q
  simp only [TensorValuation.comapSubmoduleIdentity_18, rangeIdentity_20, Set.range_comp, e] at h1
  linarith [posBound_10 ψ b (pos' := fun o : Option A => o.elim q pos) (e ▸ hp)]

private theorem rangeLePos [Nonempty A'] (b : B) (pos' : A' → R) (Z : Finset R) :
    ∀ (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), Set.range pos ⊆ Set.range pos' ∪ Z →
      ψ.I b pos ≤ ψ.I b pos' +
        (sinInProof (Subtype.val '' (Set.range pos' ∪ Z)) - sinInProof (Subtype.val '' Set.range pos')) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro A _ _ pos hp
    simpa using posBound_10 ψ b (pos' := pos') (hp.trans (by simp))
  | insert q Z _ ih =>
    intro A _ _ pos hp
    rw [Finset.coe_insert, Set.union_insert] at hp ⊢
    have e0 : Set.range (Sum.elim pos' (Subtype.val : Z → R)) = Set.range pos' ∪ ↑Z := by
      simp [Set.Sum.elim_range]
    have h2 := posBound_8 hG h b (Sum.elim pos' (Subtype.val : Z → R)) q (pos' := pos) (e0 ▸ hp)
    rw [e0] at h2
    linarith [ih _ _ e0.le]

theorem posBound_6 [Nonempty A'] (b : B) {K : Set EuclideanPlane} (hK : Bornology.IsBounded K)
    (pos : A → R) (hp : ∀ a, (pos a : EuclideanPlane) ∈ K) (pos' : A' → R) (hp' : ∀ a, (pos' a : EuclideanPlane) ∈ K) :
    ψ.I b pos ≤ sinInProof K + (ψ.I b pos' - sinInProof (Set.range (Subtype.val ∘ pos'))) := by
  classical
  have h2 : sinInProof (Subtype.val '' (Set.range pos' ∪ ↑(univ.image pos))) ≤ sinInProof K :=
    eqEmptyOrNonemptyValueNonnegLe (Set.image_subset_iff.2 (Set.union_subset (Set.range_subset_iff.2 hp')
      fun x hx => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx; exact hp a)) hK
  rw [Set.range_comp]
  linarith [rangeLePos hG h b pos' (univ.image pos) A pos
    fun x hx => Or.inr (by simpa using hx)]

theorem posBound_7 (b : B) (pos pos' : A → R) {δ : ℝ}
    (hd : ∀ a, dist (pos a : EuclideanPlane) (pos' a) ≤ δ) :
    ψ.I b pos ≤ ψ.I b pos' + Fintype.card A * δ := by
  have h1 := ψ.posBound_2 hG (F := F.toTensorValuation.comapSubmodule Subtype.val) (fun T y => h T y) b pos' pos
  simp [F.d_eq_dist] at h1
  have h2 := Finset.sum_le_card_nsmul univ (fun a => dist (pos' a : EuclideanPlane) (pos a)) δ
    fun a _ => by rw [dist_comm]; exact hd a
  simp at h2
  linarith
end

end ArithmeticProofFramework.FlatRealization.PosIsBoundedTheory
