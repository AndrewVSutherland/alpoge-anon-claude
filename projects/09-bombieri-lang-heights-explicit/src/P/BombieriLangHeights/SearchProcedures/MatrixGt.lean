import P.BombieriLangHeights.SearchProcedures.AevalDistinct

noncomputable section

namespace Arithmetic.SearchHeights.GetDCondition

open MvPolynomial V.SchemeSetting

section Lists

theorem getIdentity_2 {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) {l : ℕ} (h : l < T.length) :
    comapEqValuation T x l = x (T.get ⟨l, h⟩) := by
  simp [comapEqValuation, List.getD_eq_getElem?_getD, h]

theorem valueEqZero_754 {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) {l : ℕ} (h : T.length ≤ l) :
    comapEqValuation T x l = 0 := by
  simp [comapEqValuation, List.getD_eq_getElem?_getD, h]

theorem rangeIdentity_15 {R : Type} [Zero R] (N : ℕ) (x : ℕ → R) (l : ℕ) :
    comapEqValuation (List.range N) x l = if l < N then x l else 0 := by
  split_ifs with h
  · rw [getIdentity_2 _ _ (by simpa using h)]
    simp
  · exact valueEqZero_754 _ _ (by simpa using h)

theorem compApplyGetIdentityEq {R S : Type} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0) (T : List ℕ) (x : ℕ → R) :
    f ∘ comapEqValuation T x = comapEqValuation T (f ∘ x) := by
  funext l
  by_cases h : l < T.length
  · simp only [Function.comp_apply, getIdentity_2 _ _ h]
  · simp only [Function.comp_apply, valueEqZero_754 _ _ (not_lt.1 h), hf]

theorem rangeIdentity_134 {R : Type} [Zero R] {N : ℕ} {T : List ℕ} (hT : ∀ i ∈ T, i < N) (x : ℕ → R) :
    comapEqValuation T (comapEqValuation (List.range N) x) = comapEqValuation T x := by
  funext l
  by_cases h : l < T.length
  · rw [getIdentity_2 _ _ h, getIdentity_2 _ _ h, rangeIdentity_15]
    simp only [hT _ (List.get_mem _ _), ↓reduceIte]
  · rw [valueEqZero_754 _ _ (not_lt.1 h), valueEqZero_754 _ _ (not_lt.1 h)]

theorem arithmeticSearchHeightsEq {R S : Type} (f : R → S) (a : R) (x : ℕ → R) : f ∘ logGtRec a x = logGtRec (f a) (f ∘ x) := by
  funext i
  cases i <;> rfl

@[simp] theorem searchProcedureEqZero {R : Type} [CommRing R] (x : ℕ → R) : SearchProcedure.val x [] = 0 := rfl

@[simp] theorem searchProcedureIdentity_6 (l : ℕ) : SearchProcedure.tendstoBound l [] = [] := rfl

theorem aevalAevalMemGen {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (S : Subalgebra R A) (x : ℕ → A)
    (hx : ∀ i, x i ∈ S) (p : SearchProcedure) : p.val x ∈ S := by
  have h := unfoldSearchProcedureGt (S.val : S →+* A) (fun i => ⟨x i, hx i⟩) p
  have e : (S.val : S →+* A) ∘ (fun i => (⟨x i, hx i⟩ : S)) = x := rfl
  rw [e] at h
  rw [← h]
  exact SetLike.coe_mem _

end Lists

variable (c : SpacePtsConditionCondition) (N : ℕ) (T : List ℕ) (η : ℕ → ℂ)

theorem coordEqZero {j : ℕ} (h : c.2.1.length ≤ j) : c.coordImpl N T η j = 0 := by
  simp [SpacePtsConditionCondition.coordImpl, List.getElem?_eq_none h]

def detIdentity_2 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range (c.coordImpl N T η))

def supIdentity : detIdentity_2 c N T η →+* ℂ := (detIdentity_2 c N T η).val

theorem injectiveSupIdentity : Function.Injective (supIdentity c N T η) := Subtype.val_injective

def isTranscendenceBasisEqTrdeg (j : ℕ) : detIdentity_2 c N T η := ⟨c.coordImpl N T η j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩

@[simp] theorem supIdentityEqCoord (j : ℕ) : supIdentity c N T η (isTranscendenceBasisEqTrdeg c N T η j) = c.coordImpl N T η j := rfl

theorem supIdentityEqCoord_2 : supIdentity c N T η ∘ isTranscendenceBasisEqTrdeg c N T η = c.coordImpl N T η := rfl

def detIdentity_14 (i : ℕ) : detIdentity_2 c N T η :=
  (c.2.2.2.2.1.getD i ([], [])).1.val (isTranscendenceBasisEqTrdeg c N T η) / (c.2.2.2.2.1.getD i ([], [])).2.val (isTranscendenceBasisEqTrdeg c N T η)

theorem supIdentityIdentity_14 (i : ℕ) : supIdentity c N T η (detIdentity_14 c N T η i) = c.natDegreeIdentity N T η i := by
  rw [detIdentity_14, map_div₀, unfoldSearchProcedureGt, unfoldSearchProcedureGt, supIdentityEqCoord_2]
  rfl

theorem valueEqZero_273 {j : ℕ} (h : c.2.1.length ≤ j) : isTranscendenceBasisEqTrdeg c N T η j = 0 :=
  Subtype.ext (coordEqZero c N T η h)

theorem intermediateFieldEqTop_38 : IntermediateField.adjoin ℚ (Set.range (isTranscendenceBasisEqTrdeg c N T η)) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem intermediateFieldEqTop_27 {M : ℕ} (hM : M + 1 = c.2.1.length) :
    IntermediateField.adjoin ℚ (Set.range fun j : Fin (M + 1) => isTranscendenceBasisEqTrdeg c N T η j) = ⊤ := by
  rw [eq_top_iff, ← intermediateFieldEqTop_38 c N T η, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  by_cases h : j < M + 1
  · exact IntermediateField.subset_adjoin _ _ ⟨⟨j, h⟩, rfl⟩
  · rw [valueEqZero_273 c N T η (by omega)]
    exact zero_mem _

variable {c N T η} (hvImpl : c.IsAdmissibleImpl N T η) (hT : ∀ i ∈ T, i < N)

include hvImpl in
theorem valueNonneg_19 {i : ℕ} (hi : i < N) : η i ∈ detIdentity_2 c N T η := by
  rcases hvImpl.2.2.2.2.1 i hi with h | ⟨j, -, h⟩
  · rw [h]
    exact zero_mem _
  · rw [h]
    exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩

def arithmeticSchemeSetting (l : Fin T.length) : detIdentity_2 c N T η := ⟨η (T.get l), valueNonneg_19 hvImpl (hT _ (List.get_mem _ _))⟩

def matrixGt_3 (l : ℕ) : detIdentity_2 c N T η := if h : l < T.length then arithmeticSchemeSetting hvImpl hT ⟨l, h⟩ else 0

theorem supIdentityIdentity_34 : supIdentity c N T η ∘ matrixGt_3 hvImpl hT = comapEqValuation T η := by
  funext l
  unfold matrixGt_3
  by_cases h : l < T.length
  · simp only [Function.comp_apply, h, ↓reduceDIte, getIdentity_2 _ _ h]
    rfl
  · simp only [Function.comp_apply, h, ↓reduceDIte, map_zero, valueEqZero_754 _ _ (not_lt.1 h)]

theorem supIdentityIdentity_12 (p : SearchProcedure) (a : detIdentity_2 c N T η) :
    supIdentity c N T η (p.val (logGtRec a (matrixGt_3 hvImpl hT))) = p.val (logGtRec (supIdentity c N T η a) (comapEqValuation T η)) := by
  rw [unfoldSearchProcedureGt, arithmeticSearchHeightsEq, supIdentityIdentity_34]

theorem algebraicIndependent_11 (hg : FilterCondition T η) : AlgebraicIndependent ℚ (arithmeticSchemeSetting hvImpl hT) :=
  AlgebraicIndependent.of_comp (detIdentity_2 c N T η).val hg

theorem isAlgebraicAdjoin_37 (hL : SearchProcedureMvPolynomialCondition) (j : ℕ) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range (arithmeticSchemeSetting hvImpl hT))) (isTranscendenceBasisEqTrdeg c N T η j) := by
  by_cases hj : j < c.2.1.length
  · obtain ⟨-, hs0, hs1⟩ := hvImpl.2.2.2.1 j hj
    refine isAlgebraicInProof_41 hL _ (c.2.2.1.getD j []) _ (matrixGt_3 hvImpl hT) (fun i => ?_) ?_ ?_
    · unfold matrixGt_3
      split_ifs
      · exact Algebra.subset_adjoin ⟨_, rfl⟩
      · exact zero_mem _
    · exact injectiveSupIdentity c N T η ((supIdentityIdentity_12 hvImpl hT _ _).trans (hs0.trans (map_zero _).symm))
    · intro h
      apply hs1
      rw [← supIdentityEqCoord, ← supIdentityIdentity_12 hvImpl hT, h, map_zero]
  · rw [valueEqZero_273 c N T η (not_lt.1 hj)]
    exact isAlgebraic_zero

theorem isAlgebraicAdjoin_29 (hL : SearchProcedureMvPolynomialCondition) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (arithmeticSchemeSetting hvImpl hT))) (detIdentity_2 c N T η) := by
  let S := Algebra.adjoin ℚ (Set.range (arithmeticSchemeSetting hvImpl hT))
  let C : IntermediateField ℚ (detIdentity_2 c N T η) :=
    { (Subalgebra.algebraicClosure S (detIdentity_2 c N T η)).restrictScalars ℚ with
      inv_mem' := fun x hx => (IsAlgebraic.inv_iff (R := S)).2 hx }
  have h : ⊤ ≤ C := by
    rw [← intermediateFieldEqTop_38 c N T η, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact isAlgebraicAdjoin_37 hvImpl hT hL j
  exact ⟨fun x => h trivial⟩

theorem isTranscendenceBasisInProof_15 (hL : SearchProcedureMvPolynomialCondition) (hg : FilterCondition T η) : IsTranscendenceBasis ℚ (arithmeticSchemeSetting hvImpl hT) :=
  (algebraicIndependent_11 hvImpl hT hg).isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraicAdjoin_29 hvImpl hT hL)

end Arithmetic.SearchHeights.GetDCondition
