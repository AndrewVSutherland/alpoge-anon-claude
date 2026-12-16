import P.BombieriLangHeights.SearchProcedures.IsAdmissible

noncomputable section

namespace Arithmetic.SearchHeights

open MvPolynomial V.SchemeSetting V.EffectiveForm

namespace IntegralCondition_3

lemma unfoldSearchProcedureGt {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : ℕ → R) (p : SearchProcedure) :
    φ (p.val x) = p.val (φ ∘ x) := by
  simp only [SearchProcedure.val, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  obtain ⟨b, l⟩ := m
  cases b <;> simp [map_list_prod, List.map_map]

lemma rangeIdentity_15 {R : Type} [Zero R] (n : ℕ) (y : ℕ → R) (j : ℕ) :
    comapEqValuation (List.range n) y j = if j < n then y j else 0 := by
  by_cases h : j < n <;> simp [comapEqValuation, List.getD_eq_getElem?_getD, h]

lemma getIdentity {R : Type} [Zero R] (T : List ℕ) (y : ℕ → R) (j : ℕ) :
    comapEqValuation T y j = if h : j < T.length then y (T.get ⟨j, h⟩) else 0 := by
  by_cases h : j < T.length <;> simp [comapEqValuation, List.getD_eq_getElem?_getD, h]

def starRingEndEqPadicAlgCl (N : ℕ) (U : SearchProcedure) : MvPolynomial (Fin N) ℤ := U.val fun j => if h : j < N then X ⟨j, h⟩ else 0

def ev (N : ℕ) (U : SearchProcedure) (η : ℕ → ℂ) : ℂ := U.val (comapEqValuation (List.range N) η)

lemma aevalEqSum_6 {R : Type} [CommRing R] (n : ℕ) (w : Fin n → R) (U : SearchProcedure) :
    aeval w (starRingEndEqPadicAlgCl n U) = U.val fun j => if h : j < n then w ⟨j, h⟩ else 0 := by
  have := unfoldSearchProcedureGt (aeval w).toRingHom (fun j => if h : j < n then (X ⟨j, h⟩ : MvPolynomial (Fin n) ℤ) else 0) U
  refine this.trans (congrArg (fun y => SearchProcedure.val y U) (funext fun j => ?_))
  by_cases h : j < n <;> simp [h]

lemma renameRange (n : ℕ) (U : SearchProcedure) :
    rename Fin.val (starRingEndEqPadicAlgCl n U) = U.val (comapEqValuation (List.range n) (X : ℕ → MvPolynomial ℕ ℤ)) := by
  have := unfoldSearchProcedureGt (rename (R := ℤ) (Fin.val : Fin n → ℕ)).toRingHom
    (fun j => if h : j < n then (X ⟨j, h⟩ : MvPolynomial (Fin n) ℤ) else 0) U
  refine this.trans (congrArg (fun y => SearchProcedure.val y U) (funext fun j => ?_))
  by_cases h : j < n <;> simp [h, rangeIdentity_15]

lemma optionEquivLeftEqAeval (N : ℕ) (U : SearchProcedure) (η : ℕ → ℂ) : ev N U η = aeval (fun i : Fin N => η i) (starRingEndEqPadicAlgCl N U) := by
  rw [aevalEqSum_6]
  unfold ev
  congr 1
  funext j
  by_cases h : j < N <;> simp [h, rangeIdentity_15]

lemma valueEqZero_618 {N : ℕ} {η x : ℕ → ℂ} (h : BelowInProof N η x) (U : SearchProcedure) (hU : ev N U η = 0) : ev N U x = 0 := by
  rw [optionEquivLeftEqAeval] at hU ⊢; exact h _ hU

lemma belowInProof_14 {N : ℕ} {a b c : ℕ → ℂ} (h₁ : BelowInProof N a b) (h₂ : BelowInProof N b c) : BelowInProof N a c :=
  fun f hf => h₂ f (h₁ f hf)

lemma mvPolynomialIdentity_26 (σ : ℂ →+* ℂ) {N : ℕ} (w : Fin N → ℂ) (f : MvPolynomial (Fin N) ℤ) :
    σ (aeval w f) = aeval (σ ∘ w) f := by
  induction f using MvPolynomial.induction_on <;> simp_all

lemma belowInProof_19 {N : ℕ} {η x : ℕ → ℂ} (σ : ℂ →+* ℂ) (h : ∀ i < N, σ (η i) = x i) : BelowInProof N x η := by
  intro f hf
  have h' : (σ ∘ fun i : Fin N => η i) = fun i : Fin N => x i := funext fun i => h i i.2
  rw [← h', ← mvPolynomialIdentity_26] at hf
  exact σ.injective (hf.trans (map_zero σ).symm)

lemma unfoldMapCongrLeftEq {T : List ℕ} {N : ℕ} (hT : ∀ i ∈ T, i < N) {η η' : ℕ → ℂ} (h : ∀ i < N, η i = η' i) :
    comapEqValuation T η = comapEqValuation T η' := by
  funext l; unfold comapEqValuation; congr 1; exact List.map_congr_left fun i hi => h i (hT i hi)

lemma isAdmissible_congr (c : SpacePtsConditionCondition) {N : ℕ} {T : List ℕ} (hT : ∀ i ∈ T, i < N) {η η' : ℕ → ℂ}
    (h : ∀ i < N, η i = η' i) (hvImpl : c.IsAdmissibleImpl N T η) : c.IsAdmissibleImpl N T η' := by
  have h1 := unfoldMapCongrLeftEq hT h
  have h2 := unfoldMapCongrLeftEq (T := List.range N) (fun i hi => List.mem_range.1 hi) h
  have hc : c.coordImpl N T η = c.coordImpl N T η' := by funext j; unfold SpacePtsConditionCondition.coordImpl; rw [h1, h2]
  have hs : c.valuationIdentity_5 N T η = c.valuationIdentity_5 N T η' := by funext l j; unfold SpacePtsConditionCondition.valuationIdentity_5; rw [hc, h1]
  have hf : c.natDegreeIdentity N T η = c.natDegreeIdentity N T η' := by funext i; unfold SpacePtsConditionCondition.natDegreeIdentity; rw [hc]
  have hm : c.adjugateEqPerm N T η = c.adjugateEqPerm N T η' := by funext b I; unfold SpacePtsConditionCondition.adjugateEqPerm; rw [hs, hc]
  unfold SpacePtsConditionCondition.IsAdmissibleImpl at hvImpl ⊢
  rw [h1, hc, hf, hm] at hvImpl
  obtain ⟨a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7⟩ := hvImpl
  exact ⟨a1, a2, a3, a4Impl, fun i hi => by rw [← h i hi]; exact ackBound_2 i hi, ackBound_3, a7⟩

lemma isAdmissibleInProof_11 (hD : PrimcodableComputablePureREPredData) (hV : IsAdmissibleSearchProcedureCondition) (c : SpacePtsConditionCondition) {N : ℕ} {T : List ℕ}
    (hT : ∀ i ∈ T, i < N) {η x : ℕ → ℂ} (σ : ℂ →+* ℂ) (h : ∀ i < N, σ (η i) = x i) (hvImpl : c.IsAdmissibleImpl N T η) :
    c.IsAdmissibleImpl N T x :=
  isAdmissible_congr c hT h (hD.map hV.1.1 ((N, T), c) η σ hvImpl)

lemma boundedRenameRange (hC : PrimcodableComputableVarREPredData) (hB : MvPolynomialBoundedDegreeCondition) {s : ℕ} {T : List ℕ} {x : ℕ → ℂ} (D : SearchProcedure)
    (hs : size D ≤ s) (h0 : D.val (comapEqValuation (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0)
    (hz : D.val (comapEqValuation T x) = 0) : SubringMulVecCondition s T x := by
  refine ⟨starRingEndEqPadicAlgCl T.length D, fun hp => h0 ?_, (hB _ Unit _ _ _ 0).1 hs (hC.bounded D _ fun i => ?_), ?_⟩
  · rw [← renameRange, hp, map_zero]
  · by_cases h : i < T.length
    · exact Or.inr ⟨⟨i, h⟩, by simp [h]⟩
    · exact Or.inl (by simp [h])
  · rw [aevalEqSum_6]
    refine (congrArg (fun y => SearchProcedure.val y D) (funext fun j => ?_)).trans hz
    rw [getIdentity]

lemma existsNilCons_4 {α β : Type} (S : List α) (p : α → β → Prop) (h : ∀ a ∈ S, ∃ b, p a b) :
    ∃ B : List β, (∀ b ∈ B, ∃ a ∈ S, p a b) ∧ ∀ a ∈ S, ∃ b ∈ B, p a b := by
  induction S with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a S ih =>
    obtain ⟨b, hb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨B, h1, h2⟩ := ih fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    refine ⟨b :: B, fun b' hb' => ?_, fun a' ha' => ?_⟩
    · rcases List.mem_cons.1 hb' with rfl | hb'
      · exact ⟨a, List.mem_cons_self .., hb⟩
      · obtain ⟨a', ha', h'⟩ := h1 b' hb'
        exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩
    · rcases List.mem_cons.1 ha' with rfl | ha'
      · exact ⟨b, List.mem_cons_self .., hb⟩
      · obtain ⟨b', hb', h'⟩ := h2 a' ha'
        exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

end IntegralCondition_3

end Arithmetic.SearchHeights
