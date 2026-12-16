module
public import P.FaltingsHeightBounds.GaussValuationResidues.LetIIsAlgClosed

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
namespace CountableRangeCondition
open Cardinal Polynomial IntermediateField

variable [Algebra AlgebraicClosureCarrier ℂ]

def aevalMvPolynomial_5 {X : Type} [Field X] [Algebra AlgebraicClosureCarrier X] (j : X →ₐ[AlgebraicClosureCarrier] ℂ) : X ≃ₐ[AlgebraicClosureCarrier] j.fieldRange :=
  AlgEquiv.ofBijective (j.codRestrict j.fieldRange.toSubalgebra fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
    ⟨fun _ _ h => j.toRingHom.injective (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 y.2
      exact ⟨x, Subtype.ext hx⟩⟩

theorem isAlgClosedCardinalEqCardinalEq {A : IntermediateField AlgebraicClosureCarrier ℂ} [Countable A] {s : Set ℂ}
    (hs : IsTranscendenceBasis A ((↑) : s → ℂ)) : #s = #ℂ :=
  (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs Cardinal.mk_le_aleph0
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)).symm

theorem castSuccEqLast (hX : IntermediateFieldIsTranscendence) (B : IntermediateField AlgebraicClosureCarrier ℂ) [Countable B] (j : B →ₐ[AlgebraicClosureCarrier] ℂ) :
    ∃ σ : ℂ ≃ₐ[AlgebraicClosureCarrier] ℂ, ∀ x : B, σ x = j x := by
  haveI : Countable j.fieldRange := Countable.of_equiv B (aevalMvPolynomial_5 j).toEquiv
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis B ℂ
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis j.fieldRange ℂ
  obtain ⟨e⟩ := Cardinal.eq.1 ((isAlgClosedCardinalEqCardinalEq hs).trans (isAlgClosedCardinalEqCardinalEq ht).symm)
  obtain ⟨σ, hσ, -⟩ := hX B j.fieldRange (aevalMvPolynomial_5 j) s t _ _ hs ht e
  exact ⟨σ, fun x => hσ x⟩

theorem symIdentity_5 (hX : IntermediateFieldIsTranscendence) (E : Type) [Field E] [Algebra AlgebraicClosureCarrier E] [Countable E] (i i' : E →ₐ[AlgebraicClosureCarrier] ℂ) :
    ∃ σ : ℂ ≃ₐ[AlgebraicClosureCarrier] ℂ, ∀ y, σ (i y) = i' y := by
  haveI : Countable i.fieldRange := Countable.of_equiv E (aevalMvPolynomial_5 i).toEquiv
  obtain ⟨σ, hσ⟩ := castSuccEqLast hX i.fieldRange (i'.comp (aevalMvPolynomial_5 i).symm.toAlgHom)
  refine ⟨σ, fun y => ?_⟩
  have h := hσ (aevalMvPolynomial_5 i y)
  rw [show ((aevalMvPolynomial_5 i y : i.fieldRange) : ℂ) = i y from rfl] at h
  simpa using h

theorem aMemRange (hX : IntermediateFieldIsTranscendence) (E : Type) [Field E] [Algebra AlgebraicClosureCarrier E] [Countable E]
    (i : E →ₐ[AlgebraicClosureCarrier] ℂ) (a : ℂ) (ha : ∀ σ : ℂ ≃ₐ[AlgebraicClosureCarrier] ℂ, (∀ y, σ (i y) = i y) → σ a = a) : a ∈ Set.range i := by
  by_contra hna
  set A := i.fieldRange
  haveI : Countable A := Countable.of_equiv E (aevalMvPolynomial_5 i).toEquiv
  have hA : ∀ x : ℂ, x ∈ A → x ∈ Set.range i := fun x hx => AlgHom.mem_fieldRange.1 hx
  have hmem : ∀ y, i y ∈ A := fun y => AlgHom.mem_fieldRange.2 ⟨y, rfl⟩
  by_cases halg : IsAlgebraic A a
  ·
    have hint : IsIntegral A a := halg.isIntegral
    have hdegImpl : 1 < (minpoly A a).natDegree := by
      refine lt_of_le_of_ne (minpoly.natDegree_pos hint) fun h => hna ?_
      obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1 h.symm
      exact hA a (hy ▸ y.2)
    obtain ⟨b, hb, hba⟩ : ∃ b ∈ (minpoly A a).aroots ℂ, b ≠ a := by
      by_contra h
      push_neg at h
      have hnd : ((minpoly A a).aroots ℂ).Nodup :=
        nodup_roots ((minpoly.irreducible hint).separable.map)
      have hcard : ((minpoly A a).aroots ℂ).card = (minpoly A a).natDegree := by
        rw [aroots_def, IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
      have h1 := Multiset.nodup_iff_count_le_one.1 hnd a
      rw [Multiset.count_eq_card.2 fun x hx => (h x hx).symm, hcard] at h1
      omega
    have hcountImpl : Countable (adjoin A {a}) := by
      have h := cardinalMk_adjoin_le A {a}
      refine Cardinal.mk_le_aleph0_iff.1 (h.trans ?_)
      simp [Cardinal.mk_le_aleph0]
    let j := (algHomAdjoinIntegralEquiv A hint).symm ⟨b, hb⟩
    obtain ⟨σ, hσ⟩ := symIdentity_5 hX (adjoin A {a}) ((adjoin A {a}).val.restrictScalars AlgebraicClosureCarrier) (j.restrictScalars AlgebraicClosureCarrier)
    have hAdjoinRootIdentity : σ a = b := by
      have h := hσ (AdjoinSimple.gen A a)
      simpa [j, algHomAdjoinIntegralEquiv_symm_apply_gen] using h
    refine hba (hAdjoinRootIdentity ▸ ha σ fun y => ?_)
    have h := hσ (algebraMap A (adjoin A {a}) ⟨i y, hmem y⟩)
    simpa using h
  ·
    obtain ⟨t, hat, htbImpl⟩ := exists_isTranscendenceBasis_superset (R := A) (s := {a})
      (algebraicIndependent_unique_type_iff.2 (by unfold Transcendental; simpa using halg))
    obtain ⟨a₂, ha₂, hNeInProof⟩ : ∃ a₂ ∈ t, a₂ ≠ a := by
      by_contra h
      push_neg at h
      have hc : t.Countable := (Set.countable_singleton a).mono fun x hx => h x hx
      haveI := hc.to_subtype
      have h1 : #t ≤ ℵ₀ := Cardinal.mk_le_aleph0
      rw [isAlgClosedCardinalEqCardinalEq htbImpl, Cardinal.mk_complex] at h1
      exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)
    obtain ⟨σ, hMulEqSubMem, supportedInProof⟩ := hX A A (AlgEquiv.refl) t t _ _ htbImpl htbImpl
      (Equiv.swap ⟨a, hat (Set.mem_singleton a)⟩ ⟨a₂, ha₂⟩)
    have hAdjoinRootIdentity : σ a = a₂ := by
      have h := supportedInProof ⟨a, hat (Set.mem_singleton a)⟩
      simpa using h
    refine hNeInProof (hAdjoinRootIdentity ▸ ha σ fun y => ?_)
    exact hMulEqSubMem ⟨i y, hmem y⟩

theorem unfoldSymIdentity (hX : IntermediateFieldIsTranscendence) : FilterConditionCondition_28 := by
  unfold FilterConditionCondition_28 CountableRangeCondition
  intro _ E _ _ _ i
  exact ⟨fun a ha => aMemRange hX E i a ha, fun i' => symIdentity_5 hX E i i'⟩

end CountableRangeCondition

public theorem fieldRangeInProof_2 : FilterConditionCondition_28 :=
  CountableRangeCondition.unfoldSymIdentity CountableRangeCondition.letIIsAlgClosed

end Arithmetic.AbelianHeights.Dual
