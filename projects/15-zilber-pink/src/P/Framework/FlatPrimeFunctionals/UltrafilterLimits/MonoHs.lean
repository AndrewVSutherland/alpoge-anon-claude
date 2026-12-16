module

public import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.SValid
public import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.GrothendieckAddGroupAddSubmonoid
public import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.Local

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.AddSubmonoidBddBelowTheory

variable {ρ κ ρ' κ' : Type} {I : Finset BinaryIndex} {E : Finset ℝ} {q J : ColumnFunctional BinaryIndex} {ℓ : ℕ}

private theorem subsemiringDep.valid [DecidableEq ρ] [DecidableEq ρ'] {Q : PartitionPath BinaryIndex → Prop}
    {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (hI : subsemiringDep s s') (hs : s.IsAdmissible Q) : s'.IsAdmissible Q := by
  obtain ⟨e, g, h⟩ := hI
  refine ⟨fun i => by simpa [h.x] using hs.1 (g.symm i), fun j => ?_⟩
  obtain ⟨i, hi⟩ := hs.2 (e.symm j)
  exact ⟨g i, fun j' => by simpa [h.v] using hi (e.symm j')⟩

section rel
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'}

theorem idealInclusionHs (hq : MatrixIsAdmissibleCondition I E q) (hs : s.IsAdmissible (LocalImpl I E)) (hs' : s'.IsAdmissible (LocalImpl I E))
    {c : ℝ} (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁]
      (t : FilteredColumnSystem BinaryIndex ρ₁ κ₁), t.IsAdmissible (LocalImpl I E) → q (s.directSum t) ≤ q (s'.directSum t) + c) :
    ValuationSubmonoidCondition (quotientOutInProof q) (idealInclusion hs) (idealInclusion hs') c := fun u => MvPolynomialSubringCondition.adjoinEqTop u fun ht => by
  rw [idealInclusionIdentity_5, idealInclusionIdentity_5, quotientOutIdentity hq, quotientOutIdentity hq]
  exact h _ ht

theorem tendstoBound_2 (hs : s.IsAdmissible (LocalImpl I E)) : ∃ (x : ρ → PartitionPath BinaryIndex) (β : ρ → ℝ)
    (hx : ∀ j, LocalImpl I E (x j)),
    ∀ q : ColumnFunctional BinaryIndex, MatrixIsAdmissibleCondition I E q → ValuationSubmonoidCondition (quotientOutInProof q) (idealInclusion (isAdmissibleInProof hx β)) (idealInclusion hs) 0 := by
  choose g hg using hs.2
  have hA : StepSubmoduleSystemCondition (FilteredColumnSystem.identitySystem (fun j => s.x (g j)) fun j => s.β (g j)) s id g :=
    ⟨fun j i => ((hg i j).trans Matrix.one_apply.symm).symm, fun _ => rfl, fun _ => rfl⟩
  refine ⟨fun j => s.x (g j), fun j => s.β (g j), fun j => hs.1 (g j),
    fun q hq => idealInclusionHs hq _ hs fun t ht => ?_⟩
  rw [add_zero]
  exact StepSubmoduleSystemCondition.le (e := .sumCongr (.refl _) (.refl _)) hq
    (isAdmissibleInProof_3 (isAdmissibleInProof (fun j => hs.1 (g j)) _) ht) (isAdmissibleInProof_3 hs ht) (hA.mprInProof (.reflImpl t))

theorem relBound_11 (hq : MatrixIsAdmissibleCondition I E q) (hs : s.IsAdmissible (LocalImpl I E)) (hs' : s'.IsAdmissible (LocalImpl I E))
    {p : Matrix ρ' ρ ℤ} {p' : Matrix ρ ρ' ℤ} {m : Matrix κ κ' ℤ} (h₁ : p * p' = 1)
    (h₂ : p' * p = 1) (hvImpl : s'.v = p * s.v * m)
    (hm : ∀ i i', m i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) :
    ValuationSubmonoidCondition (quotientOutInProof q) (idealInclusion hs') (idealInclusion hs) 0 := by
  refine idealInclusionHs hq hs' hs fun t ht => ?_
  classical
  rw [add_zero]
  refine hq _ _ (Matrix.fromBlocks p 0 0 1) (Matrix.fromBlocks p' 0 0 1)
    (Matrix.fromBlocks m 0 0 1) (isAdmissibleInProof_3 hs ht) (isAdmissibleInProof_3 hs' ht) ?_ ?_ ?_ ?_
  iterate 3 simp [Matrix.fromBlocks_multiply, h₁, h₂, FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, hvImpl]
  · rintro (i | i) (i' | i') h
    · exact hm i i' h
    · exact (h rfl).elim
    · exact (h rfl).elim
    · obtain rfl : i = i' := by by_contra hNeInProof; exact h (Matrix.one_apply_ne hNeInProof)
      exact ⟨rfl, le_rfl⟩

theorem idealInclusionIsAdmissible (hq : MatrixIsAdmissibleCondition I E q) (htriImpl : MatrixIsAdmissibleCondition_2 I E q) (hs : s.IsAdmissible (LocalImpl I E))
    (hs' : s'.IsAdmissible (LocalImpl I E)) {u : Matrix ρ κ' ℤ} (hu : (s.blockUpperTriangular u s').IsAdmissible (LocalImpl I E)) :
    ValuationSubmonoidCondition (quotientOutInProof q) (idealInclusion (isAdmissibleInProof_3 hs hs')) (idealInclusion hu) 0 := by
  refine idealInclusionHs hq _ hu fun t ht => ?_
  have hA : subsemiringDep ((s.blockUpperTriangular u s').directSum t) (s.blockUpperTriangular (Matrix.fromCols u 0) (s'.directSum t)) :=
    ⟨Equiv.sumAssoc _ _ _, Equiv.sumAssoc _ _ _, by rintro ((j | j) | j) ((i | i) | i) <;> rfl,
      by rintro ((i | i) | i) <;> rfl, by rintro ((i | i) | i) <;> rfl⟩
  have hB := hA.valid (isAdmissibleInProof_3 hu ht)
  rw [add_zero, subsemiringDep.eq hq (isAdmissibleInProof_3 (isAdmissibleInProof_3 hs hs') ht) (isAdmissibleInProof_3 hs (isAdmissibleInProof_3 hs' ht))
    (subsemiringDepS s s' t), subsemiringDep.eq hq (isAdmissibleInProof_3 hu ht) hB hA]
  exact htriImpl _ _ _ hs (isAdmissibleInProof_3 hs' ht) hB

theorem inlHprimeEq [DecidableEq κ] (hprime : IsAdmissibleLocalCondition_5 I E q ℓ) (hs : s.IsAdmissible (LocalImpl I E))
    (hs' : s'.IsAdmissible (LocalImpl I E)) {i : κ} (hi : (s.scaleAndShiftColumn i ℓ 1).IsAdmissible (LocalImpl I E)) :
    q ((s.scaleAndShiftColumn i ℓ 1).directSum s') = q (s.directSum s') := by
  classical
  have e : (s.scaleAndShiftColumn i ℓ 1).directSum s' = (s.directSum s').scaleAndShiftColumn (.inl i) ℓ 1 := by
    simp only [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, FilteredColumnSystem.scaleAndShiftColumn]
    congr 1 <;> funext j <;> rcases j with j | j <;> try (funext k; rcases k with k | k)
    all_goals simp [Matrix.fromBlocks]
  rw [e]
  exact hprime _ _ (isAdmissibleInProof_3 hs hs') (e ▸ isAdmissibleInProof_3 hi hs')

end rel

variable {Δ : MvPolynomialSubringCondition I E →+ ℝ} (hΔ : ∀ a b c, ValuationSubmonoidCondition (quotientOutInProof q) a b c → Δ a ≤ Δ b + c)

theorem hsBetaReduce (Δ : MvPolynomialSubringCondition I E →+ ℝ) : IsAdmissibleLocalCondition I E (matrixInProof_282 Δ) := by
  intro _ _ _ _ _ _ _ _ _ _ s s' hs hs'
  beta_reduce
  rw [matrixEqIdealInclusion _ hs, matrixEqIdealInclusion _ hs', matrixEqIdealInclusion _ (isAdmissibleInProof_3 hs hs'),
    ← map_add, idealInclusionIdentity_5]

include hΔ

theorem matrixIdentity_162 (hq : MatrixIsAdmissibleCondition I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s₁ s₂ : FilteredColumnSystem BinaryIndex ρ κ} (h₁ : s₁.IsAdmissible (LocalImpl I E)) (h₂ : s₂.IsAdmissible (LocalImpl I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : FilteredColumnSystem BinaryIndex ρ₁ κ₁),
      t.IsAdmissible (LocalImpl I E) → q (s₁.directSum t) = q (s₂.directSum t) + c) :
    matrixInProof_282 Δ s₁ = matrixInProof_282 Δ s₂ + c := by
  rw [matrixEqIdealInclusion _ h₁, matrixEqIdealInclusion _ h₂]
  refine le_antisymm (hΔ _ _ _ (idealInclusionHs hq h₁ h₂ fun t ht => (h t ht).le)) ?_
  have := hΔ _ _ _ (idealInclusionHs hq h₂ h₁ (c := -c) fun t ht => by linarith [h t ht])
  linarith

theorem addIdentity_559 (hq : MatrixIsAdmissibleCondition I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s₁ s₂ : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'}
    (h₁ : s₁.IsAdmissible (LocalImpl I E)) (h₂ : s₂.IsAdmissible (LocalImpl I E)) (hs' : s'.IsAdmissible (LocalImpl I E))
    {c : ℝ} (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁]
      (t : FilteredColumnSystem BinaryIndex ρ₁ κ₁), t.IsAdmissible (LocalImpl I E) → q (s₁.directSum t) = q (s₂.directSum t) + c) :
    matrixInProof_282 Δ (s₁.directSum s') = matrixInProof_282 Δ (s₂.directSum s') + c := by
  linarith [hsBetaReduce Δ _ _ h₁ hs', hsBetaReduce Δ _ _ h₂ hs', matrixIdentity_162 hΔ hq h₁ h₂ h]

theorem idealInclusionZeroAddLe (hq : MatrixIsAdmissibleCondition I E q) (hsub : IsAdmissibleLocalCondition_3 I E q) [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible (LocalImpl I E)) : matrixInProof_282 Δ s ≤ q s := by
  have h := hΔ (idealInclusion hs) 0 (q s) fun u => MvPolynomialSubringCondition.adjoinEqTop u fun ht => by
    rw [idealInclusionIdentity_5, MvPolynomialSubringCondition.addEqA_2, quotientOutIdentity hq, quotientOutIdentity hq, add_comm]
    exact hsub _ _ hs ht
  rw [matrixEqIdealInclusion _ hs]
  simpa using h

theorem monoHs_2 (hq : MonoTriPrimeUltrafilterData I E q J ℓ) (hsub : IsAdmissibleLocalCondition_3 I E q) : MonoTriPrimeUltrafilterData I E (matrixInProof_282 Δ) J ℓ where
  mono := by
    intro _ _ _ _ _ _ _ _ _ _ s s' p p' m hs hs' h₁ h₂ hvImpl hm
    simpa [matrixEqIdealInclusion _ hs, matrixEqIdealInclusion _ hs'] using hΔ _ _ _ (relBound_11 hq.mono hs hs' h₁ h₂ hvImpl hm)
  triImpl := by
    intro _ _ _ _ _ _ _ _ _ _ s u s' hs hs' hu
    simpa [matrixEqIdealInclusion _ hu, matrixEqIdealInclusion _ (isAdmissibleInProof_3 hs hs')] using
      hΔ _ _ _ (idealInclusionIsAdmissible hq.mono hq.triImpl hs hs' hu)
  prime := by
    intro _ _ _ _ _ _ s i hs hi
    exact (matrixIdentity_162 hΔ hq.mono hi hs fun t ht =>
      (inlHprimeEq hq.prime hs ht hi).trans (add_zero _).symm).trans (add_zero _)
  move := by
    intro _ _ _ _ _ _ _ _ _ _ s s' g hs hs' hg
    refine (addIdentity_559 hΔ hq.mono ?_ hs hs' fun t ht =>
      (hq.move s t g hs ht hg).trans (add_zero _).symm).trans (add_zero _)
    exact ⟨fun i => localMove (hs.1 i) hg, hs.2⟩
  context := by
    intro _ _ _ _ _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h₁ hx' h₂ hI hI₁ hI₂
    refine (addIdentity_559 hΔ hq.mono ?_ hs hs' fun t ht =>
      (hq.context s t I₁ I₂ x' hs ht h₁ hx' h₂ hI hI₁ hI₂).trans (add_zero _).symm).trans
      (add_zero _)
    exact ⟨fun i => localInProof (hs.1 i) hx', hs.2⟩
  raise := by
    intro _ _ _ _ _ _ _ _ _ _ s s' c hs hs'
    refine addIdentity_559 hΔ hq.mono ?_ hs hs' fun t ht => hq.raise s t c hs ht
    exact hs
  le := by
    intro _ _ _ _ _ s hs
    exact (idealInclusionZeroAddLe hΔ hq.mono hsub hs).trans (hq.le s hs)

end ArithmeticProofFramework.FlatRealization.AddSubmonoidBddBelowTheory
