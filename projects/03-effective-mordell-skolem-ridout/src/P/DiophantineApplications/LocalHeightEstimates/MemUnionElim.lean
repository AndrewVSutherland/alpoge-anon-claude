module
public import P.DiophantineApplications.LocalHeightEstimates.ArithmeticFrameCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open IntermediateField

namespace CharZeroSmoothCondition
section Kernel
variable {k L : Type} [Field k] [Field L] [Algebra k L]

private def intermediateFieldInProof_31 (D : Derivation k L L) : IntermediateField k L where
  carrier := {a | D a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [Derivation.leibniz, ha, hb]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [ha, hb]
  algebraMap_mem' c := by
    simp only [Set.mem_ofPred_eq]
    exact D.map_algebraMap c
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    simp [Derivation.leibniz_inv, ha]

private theorem valueEqZero_478 (D : Derivation k L L) {S : Set L} (hS : ∀ s ∈ S, D s = 0)
    {u : L}
    (hu : u ∈ adjoin k S) : D u = 0 :=
  (adjoin_le_iff.mpr (fun s hs => hS s hs) : adjoin k S ≤ intermediateFieldInProof_31 D) hu

end Kernel

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {M : Type}
  [DecidableEq M]
  (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M))

private theorem inrEqZero_14 {i i' : M} (h : i' ≠ i) {u : P.L}
    (hu : u ∈ P.intermediateFieldGt (insert (.inr i) (Set.range Sum.inl))) : P.pd (.inr i') u = 0 := by
  refine valueEqZero_478 (P.pd (.inr i')) ?_ hu
  intro s hs
  simp only [Set.mem_iUnion, Set.mem_range] at hs
  obtain ⟨p, hp, f, rfl⟩ := hs
  have hNeInProof : (Sum.inr i' : 𝓑.CardCarrier ⊕ M) ≠ p := by
    rcases hp with rfl | ⟨a, rfl⟩
    · simpa using h
    · simp
  simp only [P.hEqInProof, hNeInProof, ↓reduceIte]

open Classical in
private def finsuppMembership [Fintype M] (r : M → ℕ) (finiteSet_6 : M → Finset P.L) (finiteSet_2 : Finset K)
    (R : M → Finset P.L) (i : M) :
    Finset P.L :=
  finiteSet_6 i ∪ finiteSet_2.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ∪
    (Finset.univ.filter fun l => r l < r i).image
      (fun l => P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∪ R i

open Classical in
private theorem inrSubsetFinsuppMembership [Fintype M] (r : M → ℕ) (finiteSet_6 : M → Finset P.L) (finiteSet_2 : Finset K)
    (R : M → Finset P.L) (i : M) :
    finiteSet_6 i ∪ finiteSet_2.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ⊆ finsuppMembership P r finiteSet_6 finiteSet_2 R i :=
  fun _ hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)

open Classical in
private theorem inrMemFinsuppMembership [Fintype M] (r : M → ℕ) (finiteSet_6 : M → Finset P.L) (finiteSet_2 : Finset K)
    (R : M → Finset P.L)
    {i l : M} (h : r l < r i) : P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ finsuppMembership P r finiteSet_6 finiteSet_2 R i := by
  unfold finsuppMembership
  refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
  exact Finset.mem_image.mpr ⟨l, by simpa using h, rfl⟩

open Classical in
private theorem uMemFinsuppMembership [Fintype M] (r : M → ℕ) (finiteSet_6 : M → Finset P.L) (finiteSet_2 : Finset K)
    (R : M → Finset P.L)
    {i : M} {u : P.L} (h : u ∈ R i) : u ∈ finsuppMembership P r finiteSet_6 finiteSet_2 R i :=
  Finset.mem_union_right _ h

open Classical in
private theorem uMemInr [Fintype M] (r : M → ℕ) (finiteSet_6 : M → Finset P.L) (finiteSet_2 : Finset K)
    (R : M → Finset P.L) {i : M} {u : P.L} (hu : u ∈ finsuppMembership P r finiteSet_6 finiteSet_2 R i) :
    u ∈ finiteSet_6 i ∨ (∃ f ∈ finiteSet_2, u = P.x (.inr i) f) ∨
      (∃ l, l ≠ i ∧ u = P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∨ u ∈ R i := by
  simp only [finsuppMembership, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases hu with ((hu | ⟨f, hf, rfl⟩) | ⟨l, hl, rfl⟩) | hu
  · exact Or.inl hu
  · exact Or.inr (Or.inl ⟨f, hf, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨l, fun h => by subst h; exact lt_irrefl _ hl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr hu))

open Classical in
private theorem inrFinsuppMembership_2 [Fintype M] (r : M → ℕ) (hr : Function.Injective r)
    (finiteSet_6 : M → Finset P.L)
    (finiteSet_2 : Finset K) (R : M → Finset P.L)
    (hc : ∀ i, ∀ u ∈ finiteSet_6 i, u ∈ P.intermediateFieldGt (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0)
    (h₀ : ∀ u ∈ finiteSet_2, 𝓑.D u ≠ 0)
    (hR : ∀ i, ∀ u ∈ R i, P.pd (.inr i) u ≠ 0 ∧ ∀ i', r i < r i' → P.pd (.inr i') u = 0) :
    FromBlocksDetCondition (P.pd ∘ Sum.inr) (finsuppMembership P r finiteSet_6 finiteSet_2 R) := by
  refine ⟨r, hr, fun i u hu => ?_⟩
  simp only [Function.comp_apply]
  simp only [finsuppMembership, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases hu with ((hu | ⟨f, hf, rfl⟩) | ⟨l, hl, rfl⟩) | hu
  · refine ⟨(hc i u hu).2, fun i' hi' => inrEqZero_14 P ?_ (hc i u hu).1⟩
    rintro rfl
    exact lt_irrefl _ hi'
  · refine ⟨?_, fun i' hi' => ?_⟩
    · simp only [P.hEqInProof, ↓reduceIte]
      intro h
      exact h₀ f hf ((P.x (.inr i)).injective (h.trans (map_zero _).symm))
    · have hNeInProof : (Sum.inr i' : 𝓑.CardCarrier ⊕ M) ≠ .inr i := by
        rintro ⟨⟩
        exact lt_irrefl _ hi'
      simp only [P.hEqInProof, hNeInProof, ↓reduceIte]
  · have hli : (Sum.inr i : 𝓑.CardCarrier ⊕ M) ≠ .inr l := by
      rintro ⟨⟩
      exact lt_irrefl _ hl
    refine ⟨?_, fun i' hi' => ?_⟩
    · simp [P.hEqInProof, hli, 𝓑.hOneIdentity]
    · have h1 : (Sum.inr i' : 𝓑.CardCarrier ⊕ M) ≠ .inr i := by
        rintro ⟨⟩
        exact lt_irrefl _ hi'
      have h2 : (Sum.inr i' : 𝓑.CardCarrier ⊕ M) ≠ .inr l := by
        rintro ⟨⟩
        exact lt_irrefl _ (hl.trans hi')
      simp only [map_sub, P.hEqInProof, h1, h2, ↓reduceIte, sub_zero]
  · exact hR i u hu

section Order
variable {N : Type} [Fintype N]

open Classical in
private def powerSeriesDualNumber (A : Set N) (x : N) : ℕ :=
  if x ∈ A then Fintype.equivFin N x else Fintype.card N + Fintype.equivFin N x

open Classical in
private theorem injectiveInProof_223 (A : Set N) : Function.Injective (powerSeriesDualNumber A) := by
  intro x y h
  have hx := (Fintype.equivFin N x).isLt
  have hy := (Fintype.equivFin N y).isLt
  apply (Fintype.equivFin N).injective
  apply Fin.ext
  unfold powerSeriesDualNumber at h
  split_ifs at h <;> omega

open Classical in
private theorem equivFinIsLtLt (A : Set N) {x y : N} (hx : x ∈ A) (hy : y ∉ A) :
    powerSeriesDualNumber A x < powerSeriesDualNumber A y := by
  have := (Fintype.equivFin N x).isLt
  simp only [powerSeriesDualNumber, hx, hy, ↓reduceIte]
  omega

open Classical in
private theorem cardStrictBound_14 (A : Set N) (x : N) : powerSeriesDualNumber A x < 2 * Fintype.card N := by
  have := (Fintype.equivFin N x).isLt
  unfold powerSeriesDualNumber
  split_ifs <;> omega

end Order

end CharZeroSmoothCondition

open Classical CharZeroSmoothCondition in
theorem memUnionElim : CharZeroSmoothCondition := by
  intro hGNotMemIdeal k K _ _ _ _ hK 𝓑 _ M _ _ P j o a₀ a₁ ho ha finiteSet_6 finiteSet_2 fixInProof_5 hc h₀ h₁
  have h₀₁ : ∀ u ∈ finiteSet_2 ∪ fixInProof_5, 𝓑.D u ≠ 0 := fun u hu => (Finset.mem_union.mp hu).elim (h₀ u) (h₁ u)
  have hgen := (hGNotMemIdeal k K hK 𝓑 M P j).2 o ho a₀ a₁ ha
  let r : M → ℕ := powerSeriesDualNumber (insert o (Set.range j))
  have hr : Function.Injective r := injectiveInProof_223 _
  let r' : M → ℕ := fun x => 2 * Fintype.card M - r x
  have hKernel : ∀ x y, r' x < r' y ↔ r y < r x := by
    intro x y
    have hx : r x < 2 * Fintype.card M := cardStrictBound_14 _ x
    have hy : r y < 2 * Fintype.card M := cardStrictBound_14 _ y
    simp only [r']
    omega
  have hr' : Function.Injective r' := by
    intro x y h
    apply hr
    have h1 := (hKernel x y).not.mp (by omega)
    have h2 := (hKernel y x).not.mp (by omega)
    omega
  let R : M → Finset P.L := fun i => if i ∈ insert o (Set.range j) then ∅ else {matrixIdentity_3 P j o a₀ a₁ i}
  refine ⟨finsuppMembership P r finiteSet_6 (finiteSet_2 ∪ fixInProof_5) R, finsuppMembership P r' finiteSet_6 (finiteSet_2 ∪ fixInProof_5) fun _ => ∅, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine inrFinsuppMembership_2 P r hr finiteSet_6 _ R hc h₀₁ fun i u hu => ?_
    by_cases hi : i ∈ insert o (Set.range j)
    · simp only [R, hi, ↓reduceIte] at hu
      simp at hu
    simp only [R, hi, ↓reduceIte, Finset.mem_singleton] at hu
    subst hu
    refine ⟨fun h => (hgen i hi).1 ?_, fun i' hi' => ?_⟩
    · rw [Corollaries.Curves.valuationIdentity_5, h, zero_div]
    · have hInsertIdentity_2 : i' ∉ insert o (Set.range j) := fun h =>
        lt_asymm hi' (equivFinIsLtLt _ h hi)
      exact (hgen i hi).2 i' hInsertIdentity_2 (by rintro rfl; exact lt_irrefl _ hi')
  · exact inrFinsuppMembership_2 P r' hr' finiteSet_6 _ _ hc h₀₁ fun i u hu => by simp at hu
  · exact fun i => Finset.subset_inter (inrSubsetFinsuppMembership P r finiteSet_6 _ R i) (inrSubsetFinsuppMembership P r' finiteSet_6 _ _ i)
  · intro i l hli
    rcases lt_or_gt_of_ne (hr.ne hli) with h | h
    · exact Finset.mem_union_left _ (inrMemFinsuppMembership P r finiteSet_6 _ R h)
    · exact Finset.mem_union_right _ (inrMemFinsuppMembership P r' finiteSet_6 _ _ ((hKernel l i).mpr h))
  · intro i hi
    exact uMemFinsuppMembership P r finiteSet_6 _ R (by simp only [R, hi, ↓reduceIte, Finset.mem_singleton])
  · intro i u hu
    have hcases : u ∈ finiteSet_6 i ∨ (∃ f ∈ finiteSet_2 ∪ fixInProof_5, u = P.x (.inr i) f) ∨
        (∃ l, l ≠ i ∧ u = P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∨ u ∈ R i := by
      rcases Finset.mem_union.mp hu with hu | hu
      · exact uMemInr P r finiteSet_6 _ R hu
      · rcases uMemInr P r' finiteSet_6 _ _ hu with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · simp at h
    rcases hcases with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · refine Or.inr (Or.inr (Or.inr ?_))
      by_cases hi : i ∈ insert o (Set.range j)
      · simp only [R, hi, ↓reduceIte] at h
        simp at h
      · exact ⟨hi, by simpa only [R, hi, ↓reduceIte, Finset.mem_singleton] using h⟩

end Corollaries.Curves

