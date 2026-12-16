import Mathlib
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

variable {α : Type*}

def moveToFrontImpl (E : List α) (j : ℕ) : List α :=
  match E[j]? with
  | some a => a :: E.eraseIdx j
  | none => E

theorem moveToFront_eq_cons (E : List α) (j : ℕ) (hj : j < E.length) :
    moveToFrontImpl E j = (E[j]'hj) :: E.eraseIdx j := by
  simp [moveToFrontImpl, List.getElem?_eq_getElem hj]

theorem length_moveToFront (E : List α) (j : ℕ) (hj : j < E.length) :
    (moveToFrontImpl E j).length = E.length := by
  rw [moveToFront_eq_cons E j hj, List.length_cons,
    List.length_eraseIdx_add_one hj]

def indexBeforeMoveToFront (j : ℕ) : ℕ → ℕ
  | 0 => j
  | (i + 1) => if i < j then i else i + 1

theorem indexBeforeMoveToFront_zero (j : ℕ) : indexBeforeMoveToFront j 0 = j := rfl

theorem indexBeforeMoveToFront_succ (j i : ℕ) : indexBeforeMoveToFront j (i + 1) = if i < j then i else i + 1 := rfl

theorem indexBeforeMoveToFront_injective (j : ℕ) : Function.Injective (indexBeforeMoveToFront j) := by
  intro a b hab
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ i =>
      exfalso
      simp only [indexBeforeMoveToFront] at hab
      split_ifs at hab <;> omega
  | succ i =>
    cases b with
    | zero =>
      exfalso
      simp only [indexBeforeMoveToFront] at hab
      split_ifs at hab <;> omega
    | succ i' =>
      simp only [indexBeforeMoveToFront] at hab
      split_ifs at hab <;> omega

theorem indexBeforeMoveToFront_lt_length (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ)
    (hi : i < E.length) : indexBeforeMoveToFront j i < E.length := by
  cases i with
  | zero => exact hj
  | succ n =>
    show (if n < j then n else n + 1) < E.length
    split <;> omega

theorem getElem_moveToFront (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ)
    (hi : i < (moveToFrontImpl E j).length) :
    (moveToFrontImpl E j)[i]'hi =
      E[indexBeforeMoveToFront j i]'(indexBeforeMoveToFront_lt_length E j hj i (by
        rw [length_moveToFront E j hj] at hi; exact hi)) := by
  have hi' : i < E.length := by rw [length_moveToFront E j hj] at hi; exact hi
  have hlt : indexBeforeMoveToFront j i < E.length := indexBeforeMoveToFront_lt_length E j hj i hi'
  have key : (moveToFrontImpl E j)[i]? = E[indexBeforeMoveToFront j i]? := by
    rw [moveToFront_eq_cons E j hj]
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero, indexBeforeMoveToFront_zero, List.getElem?_eq_getElem hj]
    | succ m =>
      rw [List.getElem?_cons_succ, indexBeforeMoveToFront_succ]
      by_cases hm : m < j
      · rw [if_pos hm]
        simp [List.getElem?_eraseIdx_of_lt, hm]
      · rw [if_neg hm]
        have hm' : j ≤ m := by omega
        simp [List.getElem?_eraseIdx_of_ge, hm']
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hlt] at key
  exact Option.some.inj key

def indexInMoveToFront (j : ℕ) (i : ℕ) : ℕ := if i = j then 0 else if i < j then i + 1 else i

theorem indexInMoveToFront_self (j : ℕ) : indexInMoveToFront j j = 0 := by
  simp [indexInMoveToFront]

theorem indexInMoveToFront_injective (j : ℕ) : Function.Injective (indexInMoveToFront j) := by
  intro a b hab
  simp only [indexInMoveToFront] at hab
  split_ifs at hab <;> omega

theorem indexInMoveToFront_lt_length (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ) (hi : i < E.length) :
    indexInMoveToFront j i < (moveToFrontImpl E j).length := by
  rw [length_moveToFront E j hj]
  show (if i = j then 0 else if i < j then i + 1 else i) < E.length
  split_ifs <;> omega

theorem getElem_eq_getElem_moveToFront (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ)
    (hi : i < E.length) :
    E[i]'hi = (moveToFrontImpl E j)[indexInMoveToFront j i]'(indexInMoveToFront_lt_length E j hj i hi) := by
  rcases lt_trichotomy i j with h | h | h
  · have hb : indexInMoveToFront j i = i + 1 := by
      simp only [indexInMoveToFront]
      split_ifs <;> omega
    simp [moveToFront_eq_cons E j hj, hb, List.getElem_eraseIdx_of_lt, h]
  · subst h
    simp only [moveToFront_eq_cons E _ hj, indexInMoveToFront_self, List.getElem_cons_zero]
  · have hb : indexInMoveToFront j i = i := by
      simp only [indexInMoveToFront]
      split_ifs <;> omega
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hjk : j ≤ k := by omega
    simp [moveToFront_eq_cons E j hj, hb, List.getElem_eraseIdx_of_ge, hjk]

theorem mem_of_mem_moveToFront (E : List α) (j : ℕ) (hj : j < E.length) (D : α)
    (hD : D ∈ moveToFrontImpl E j) : D ∈ E := by
  rw [moveToFront_eq_cons E j hj] at hD
  rcases List.mem_cons.mp hD with h1 | h2
  · subst h1
    simp
  · exact List.mem_of_mem_eraseIdx h2

private theorem eraseIdxIdentity {β : Type*} (l : List β) (j : ℕ) (a : β)
    (ha : a ∈ l) : l[j]? = some a ∨ a ∈ l.eraseIdx j := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  exact (eq_or_ne i j).imp (fun h => by rw [← h]; exact hi)
    (fun h => List.mem_eraseIdx_iff_getElem?.2 ⟨i, h, hi⟩)

theorem dMemMoveToFront (E : List α) (j : ℕ) (hj : j < E.length) (D : α)
    (hD : D ∈ E) : D ∈ moveToFrontImpl E j := by
  rw [moveToFront_eq_cons E j hj]
  rcases eraseIdxIdentity E j D hD with h | h
  · rw [List.getElem?_eq_getElem hj] at h
    have hEqImpl : (E[j]'hj) = D := Option.some.inj h
    rw [hEqImpl]
    exact List.mem_cons.mpr (Or.inl rfl)
  · exact List.mem_cons.mpr (Or.inr h)

theorem chartAssignment_comp_of_injective {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : EtaleChart p U m) (a : ℕ → Option (Fin m))
    (E E' : List X.IdealSheafData) (σ : ℕ → ℕ)
    (hinj : Function.Injective σ)
    (hlt : ∀ i, i < E'.length → σ i < E.length)
    (hEqImpl : ∀ i, ∀ h : i < E'.length, (E'[i]'h) = E[σ i]'(hlt i h))
    (hainj : ∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j)
    (hnone : ∀ i, ∀ h : i < E.length, a i = none → restrictIdeal (E[i]'h) U = ⊤)
    (hsome : ∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
      restrictIdeal (E[i]'h) U = c.coordIdeal {t}) :
    (∀ i < E'.length, ∀ j < E'.length, ∀ t : Fin m,
        (a ∘ σ) i = some t → (a ∘ σ) j = some t → i = j) ∧
      (∀ i, ∀ h : i < E'.length, (a ∘ σ) i = none → restrictIdeal (E'[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E'.length, ∀ t : Fin m, (a ∘ σ) i = some t →
        restrictIdeal (E'[i]'h) U = c.coordIdeal {t}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj t hitImpl hjtImpl
    simp only [Function.comp_apply] at hitImpl hjtImpl
    exact hinj (hainj (σ i) (hlt i hi) (σ j) (hlt j hj) t hitImpl hjtImpl)
  · intro i h hn
    simp only [Function.comp_apply] at hn
    rw [hEqImpl i h]
    exact hnone (σ i) (hlt i h) hn
  · intro i h t ht
    simp only [Function.comp_apply] at ht
    rw [hEqImpl i h]
    exact hsome (σ i) (hlt i h) t ht

theorem inStrictNormalCrossingPosition_moveToFront {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (j : ℕ)
    (hj : j < E.length) (hE : InStrictNormalCrossingPosition p E) :
    InStrictNormalCrossingPosition p (moveToFrontImpl E j) := by
  refine ⟨?_, ?_⟩
  · intro D hD
    exact hE.1 D (mem_of_mem_moveToFront E j hj D hD)
  · intro x
    obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hE.2 x
    have hlen : (moveToFrontImpl E j).length = E.length := length_moveToFront E j hj
    have hlt : ∀ i, i < (moveToFrontImpl E j).length → indexBeforeMoveToFront j i < E.length := by
      intro i hi
      refine indexBeforeMoveToFront_lt_length E j hj i ?_
      rw [hlen] at hi
      exact hi
    have hEqImpl : ∀ i, ∀ h : i < (moveToFrontImpl E j).length,
        ((moveToFrontImpl E j)[i]'h) = E[indexBeforeMoveToFront j i]'(hlt i h) :=
      fun i h => getElem_moveToFront E j hj i h
    obtain ⟨k1Impl, k2Impl, k3⟩ := chartAssignment_comp_of_injective c a E (moveToFrontImpl E j) (indexBeforeMoveToFront j)
      (indexBeforeMoveToFront_injective j) hlt hEqImpl h1 h2 h3
    exact ⟨U, hxU, m, c, a ∘ indexBeforeMoveToFront j, k1Impl, k2Impl, k3⟩

theorem hasStrictNormalCrossingsWith_of_moveToFront_2 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (j : ℕ)
    (hj : j < E.length) (hE : InStrictNormalCrossingPosition p (moveToFrontImpl E j)) :
    InStrictNormalCrossingPosition p E := by
  obtain ⟨hsmImpl, hptImpl⟩ := hE
  refine ⟨?_, ?_⟩
  · intro D hD
    exact hsmImpl D (dMemMoveToFront E j hj D hD)
  · intro x
    obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hptImpl x
    refine ⟨U, hxU, m, c, a ∘ indexInMoveToFront j, ?_, ?_, ?_⟩
    · intro i hi i' hi' t hti hti'
      have hb := h1 (indexInMoveToFront j i) (indexInMoveToFront_lt_length E j hj i hi) (indexInMoveToFront j i')
        (indexInMoveToFront_lt_length E j hj i' hi') t hti hti'
      exact indexInMoveToFront_injective j hb
    · intro i hi hnone
      rw [getElem_eq_getElem_moveToFront E j hj i hi]
      exact h2 (indexInMoveToFront j i) (indexInMoveToFront_lt_length E j hj i hi) hnone
    · intro i hi t hsome
      rw [getElem_eq_getElem_moveToFront E j hj i hi]
      exact h3 (indexInMoveToFront j i) (indexInMoveToFront_lt_length E j hj i hi) t hsome

theorem hasStrictNormalCrossingsWithMoveTo {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (hZImpl : HasStrictNormalCrossingsWith p Z E) :
    HasStrictNormalCrossingsWith p Z (moveToFrontImpl E j) := by
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, h1, h2, h3, hZU⟩ := hZImpl x hx
  have hlt : ∀ i, i < (moveToFrontImpl E j).length → indexBeforeMoveToFront j i < E.length := by
    intro i hi
    rw [length_moveToFront E j hj] at hi
    exact indexBeforeMoveToFront_lt_length E j hj i hi
  have hEqImpl : ∀ i, ∀ h : i < (moveToFrontImpl E j).length,
      ((moveToFrontImpl E j)[i]'h) = E[indexBeforeMoveToFront j i]'(hlt i h) := by
    intro i h
    exact getElem_moveToFront E j hj i h
  obtain ⟨q1Impl, q2Impl, q3Impl⟩ :=
    chartAssignment_comp_of_injective c a E (moveToFrontImpl E j) (indexBeforeMoveToFront j) (indexBeforeMoveToFront_injective j)
      hlt hEqImpl h1 h2 h3
  exact ⟨U, hxU, m, c, a ∘ indexBeforeMoveToFront j, S, q1Impl, q2Impl, q3Impl, hZU⟩

theorem hasStrictNormalCrossingsWith_of_moveToFront {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (hZImpl : HasStrictNormalCrossingsWith p Z (moveToFrontImpl E j)) :
    HasStrictNormalCrossingsWith p Z E := by
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, h1, h2, h3, h4⟩ := hZImpl x hx
  have hlt : ∀ i, i < E.length → indexInMoveToFront j i < (moveToFrontImpl E j).length :=
    fun i hi => indexInMoveToFront_lt_length E j hj i hi
  have hEqImpl : ∀ i, ∀ h : i < E.length,
      (E[i]'h) = (moveToFrontImpl E j)[indexInMoveToFront j i]'(hlt i h) :=
    fun i h => getElem_eq_getElem_moveToFront E j hj i h
  obtain ⟨k1Impl, k2Impl, k3⟩ := chartAssignment_comp_of_injective c a (moveToFrontImpl E j) E (indexInMoveToFront j)
    (indexInMoveToFront_injective j) hlt hEqImpl h1 h2 h3
  exact ⟨U, hxU, m, c, a ∘ indexInMoveToFront j, S, k1Impl, k2Impl, k3, h4⟩

end FunctorialResolution
