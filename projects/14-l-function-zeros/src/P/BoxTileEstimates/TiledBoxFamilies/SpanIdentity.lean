module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry

variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {K : Set X}

theorem spanMemK (h : SmulBoxMatrixInfixlData K) {σ : Type} (s : Finset σ) {u : σ → X} (hu : ∀ i ∈ s, u i ∈ K) :
    boxSum s u ∈ K := by
  have hl : ∀ l : List X, (∀ x ∈ l, x ∈ K) → l.foldr (· ⊞₂ ·) 0 ∈ K := by
    intro l
    induction l with
    | nil => intro _; exact h.zero
    | cons a l ih =>
      intro halImpl
      exact h.box _ (halImpl a (List.mem_cons_self ..)) _ (ih fun x hx => halImpl x (List.mem_cons_of_mem _ hx))
  unfold boxSum
  apply hl
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact hu i (Finset.mem_toList.mp hi)

theorem spanEqZero_8 {σ : Type} (u : σ → X) : boxSum (∅ : Finset σ) u = 0 := by
  unfold boxSum
  simp

theorem spanIdentity_58 (h : SmulBoxMatrixInfixlData K) {σ : Type} [DecidableEq σ] {s s' : Finset σ} (hd : Disjoint s s')
    {u : σ → X} (hu : ∀ i ∈ s ∪ s', u i ∈ K) : boxSum (s ∪ s') u = boxSum s u ⊞₂ boxSum s' u := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.empty_union, spanEqZero_8, xIdentity]
  | @insert a s ha ih =>
    have hd' : Disjoint s s' := Finset.disjoint_of_subset_left (Finset.subset_insert a s) hd
    have hasDerivAtGtSingle : a ∉ s' := Finset.disjoint_left.mp hd (Finset.mem_insert_self a s)
    have hu' : ∀ i ∈ s ∪ s', u i ∈ K := fun i hi => hu i (by
      rcases Finset.mem_union.mp hi with hi | hi
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hi)
      · exact Finset.mem_union_right _ hi)
    have hna : a ∉ s ∪ s' := by
      intro hm
      rcases Finset.mem_union.mp hm with hm | hm
      · exact ha hm
      · exact hasDerivAtGtSingle hm
    rw [Finset.insert_union, spanIdentity_4 h hna (fun i hi => hu i (by rw [Finset.insert_union]; exact hi)),
      ih hd' hu', spanIdentity_4 h ha (fun i hi => hu i (Finset.mem_union_left _ hi))]
    have hua : u a ∈ K := hu a (Finset.mem_union_left _ (Finset.mem_insert_self a s))
    have hs : boxSum s u ∈ K := spanMemK h s fun i hi => hu' i (Finset.mem_union_left _ hi)
    have hs' : boxSum s' u ∈ K := spanMemK h s' fun i hi => hu' i (Finset.mem_union_right _ hi)
    exact (h.elimInProof hua hs hs').symm

theorem spanIdentity_68 (h : SmulBoxMatrixInfixlData K) {σ τ : Type} [DecidableEq σ] [DecidableEq τ] (e : σ ↪ τ) (s : Finset σ)
    {u : τ → X} (hu : ∀ i ∈ s.map e, u i ∈ K) : boxSum (s.map e) u = boxSum s (u ∘ e) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.map_empty, spanEqZero_8, spanEqZero_8]
  | @insert a s ha ih =>
    have hSingleIdentityDivisibility : e a ∉ s.map e := by simpa using ha
    rw [Finset.map_insert, spanIdentity_4 h hSingleIdentityDivisibility (fun i hi => hu i (by rwa [Finset.map_insert])),
      ih (fun i hi => hu i (by rw [Finset.map_insert]; exact Finset.mem_insert_of_mem hi)),
      spanIdentity_4 h ha (fun i hi => by
        obtain rfl | hi := Finset.mem_insert.mp hi
        · exact hu (e i) (by rw [Finset.map_insert]; exact Finset.mem_insert_self _ _)
        · exact hu (e i) (by rw [Finset.map_insert]; exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem e hi)))]
    rfl

theorem spanIdentity_35 (h : SmulBoxMatrixInfixlData K) {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]
    (u : σ × ι → X) (hu : ∀ k, u k ∈ K) :
    boxSum Finset.univ u = boxSum Finset.univ fun i => boxSum Finset.univ fun α => u (α, i) := by
  have key : ∀ t : Finset ι, boxSum (Finset.univ ×ˢ t) u = boxSum t fun i => boxSum Finset.univ fun α => u (α, i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => rw [Finset.product_empty, spanEqZero_8, spanEqZero_8]
    | @insert i t hi ih =>
      have hsplit : (Finset.univ : Finset σ) ×ˢ insert i t = (Finset.univ ×ˢ {i}) ∪ (Finset.univ ×ˢ t) := by
        rw [Finset.insert_eq, Finset.product_union]
      have hd : Disjoint ((Finset.univ : Finset σ) ×ˢ {i}) (Finset.univ ×ˢ t) := by
        rw [Finset.disjoint_product]
        right
        exact Finset.disjoint_singleton_left.mpr hi
      rw [hsplit, spanIdentity_58 h hd (fun k _ => hu k), ih, Finset.product_singleton, spanIdentity_68 h _ _ (fun k _ => hu k),
        spanIdentity_4 h hi (fun j _ => spanMemK h _ fun α _ => hu (α, j))]
      rfl
  rw [← key Finset.univ, Finset.univ_product_univ]

end ZeroFreeHalfPlane
