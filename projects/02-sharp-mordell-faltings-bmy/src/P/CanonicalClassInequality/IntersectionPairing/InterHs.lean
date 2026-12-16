import P.CanonicalClassInequality.IntersectionPairing.InterBoth

noncomputable section

namespace Arithmetic.Parshin.Inter

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] [Fintype ι]
  [Fintype κ] {t : Ω} {s : ι → F} {s' : κ → F} {Φ : Finset F}

theorem jLeFinrank (hP : IdealBirationalCondition) (hG : CharZeroIntermediateFieldCondition) (ht : ElimInrCondition L t) (hs : ElimCondition_2 Φ s) (Y : Finset (PlaceImpl Ω F)) :
    ∃ σ, ValuationCondition L t Φ s σ ∧ ∀ y ∈ Y, evalGt Ω s σ y = 0 := by
  have := ht.infiniteInProof
  obtain ⟨Z, h0, hZImpl⟩ := hG L Ω F t ht ι s hs.1 Φ Y hs
  obtain ⟨l, hl⟩ := hP L ι Z h0
  exact ⟨_, hZImpl l hl⟩

theorem Indep.le (k : SchemeBranchSmoothCurveIntegralData) (hA : ArithmeticInterCondition_3) (hN : NumberFieldAbelianVarietyCondition) (hM : QuantitativeImpl) (ht : ElimInrCondition L t) (hs : ElimCondition_2 Φ s)
    (hs' : ElimCondition_2 Φ s') {σ φ : F} (hσ : ValuationCondition L t Φ s σ) (h0 : φ ≠ 0) (hφ : φ ∈ pImpl Ω (aMemB Ω s'))
    (hd : ∀ x, evalGt Ω s' φ x = 0 ∨ evalGt Ω s σ x = 0) : ackBound L t s s' φ ≤ ackBound L t s' s σ := by
  choose c c1 c2 c3Impl using fun b => (((hA L Ω F t ht κ s' hs'.1 b).2 1).2 φ (by simpa using hφ)).1 h0
  have e := (hM L Ω F t ht ι s hs.1 Unit (fun _ => κ) (fun _ => s') (fun _ => 1) φ σ Φ (evalGt Ω s' φ) c hs
    (fun _ => hs') hσ h0 (by simp [evalGt]) hd (fun b => ⟨c1 b, fun V hV a ha => ?_⟩)
    (by simpa only [c2] using (spanRangeDegreeGt k hN ht hs'.1 h0 hφ).1)).2
  · simpa [ackBound, arithmeticInProof_9, c2] using e
  · obtain ⟨i, u, hu, e⟩ := c3Impl b V hV
    rw [e, inv_smul_smul₀ (c1 b)]
    simpa [mul_div_assoc] using mul_mem hu ((ha ()).2 i)

theorem keyElimCondition : FamQuantitativeCondition_2 := by
  intro k _ hA hN hM hP hG L Ω F _ _ _ _ _ _ t ht ι _ s _ κ _ s' Φ Φ' σ σ' h1 h2 h3 h4 hσ
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {s : ι → F} {s' : κ → F} {Φ Φ' σ σ'}, ElimCondition_2 Φ s → ElimCondition_2 Φ s' →
      ElimCondition_2 Φ' s → ElimCondition_2 Φ' s' → ValuationCondition L t Φ s σ → ValuationCondition L t Φ' s' σ' →
      (∀ y ∈ (evalGt Ω s σ).support, evalGt Ω s' σ' y = 0) → ackBound L t s' s σ = ackBound L t s s' σ' := by
    intro ι κ _ _ s s' Φ Φ' σ σ' h1 h2 h3 h4 hσ hσ' hd
    have hd' : ∀ x, evalGt Ω s' σ' x = 0 ∨ evalGt Ω s σ x = 0 := fun x =>
      or_iff_not_imp_right.2 fun h => hd x (Finsupp.mem_support_iff.2 h)
    exact le_antisymm (Indep.le k hA hN hM ht h4 h3 hσ' hσ.1 hσ.2.1 fun x => (hd' x).symm)
      (Indep.le k hA hN hM ht h1 h2 hσ hσ'.1 hσ'.2.1 hd')
  have two : ∀ σ', ValuationCondition L t Φ' s σ' → ackBound L t s' s σ = ackBound L t s' s σ' := fun σ' hσ' => by
    obtain ⟨τ, hτ, hz⟩ := jLeFinrank hP hG ht h2 ((evalGt Ω s σ).support ∪ (evalGt Ω s σ').support)
    exact (key h1 h2 h1 h2 hσ hτ fun y hy => hz y (Finset.mem_union_left _ hy)).trans
      (key h3 h4 h1 h2 hσ' hτ fun y hy => hz y (Finset.mem_union_right _ hy)).symm
  refine ⟨fun hσ' => ?_, two σ'⟩
  obtain ⟨τ, hτ, hz⟩ := jLeFinrank hP hG ht h3 (evalGt Ω s' σ').support
  exact (two τ hτ).trans (key h4 h3 h4 h3 hσ' hτ hz).symm

end Arithmetic.Parshin.Inter
