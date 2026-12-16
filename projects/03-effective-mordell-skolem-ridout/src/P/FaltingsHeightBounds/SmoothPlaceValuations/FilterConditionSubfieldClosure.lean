module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ValuationComapCondition
public import P.FaltingsHeightBounds.SmoothPlaceValuations.LetIToAlgebra
public import P.FaltingsHeightBounds.SmoothPlaceValuations.HcommUnionComm
public import Mathlib.FieldTheory.AlgebraicClosure
public import P.FaltingsHeightBounds.SmoothPlaceValuations.Subring2
public import P.FaltingsHeightBounds.SmoothPlaceValuations.AlgebraicIndependentMatroid
public import P.FaltingsHeightBounds.SmoothPlaceValuations.SubfieldClosure

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open Dual
open scoped NNReal

namespace FilterCondition_5

theorem mvPolynomialAevalDef_2 {F Φ Ω : Type} [Field F] [Field Φ] [Field Ω] [Algebra AlgebraicClosureCarrier F] [Algebra AlgebraicClosureCarrier Φ]
    [Algebra AlgebraicClosureCarrier Ω] {g : ℕ} (i : F →ₐ[AlgebraicClosureCarrier] Φ) (l : Φ →ₐ[AlgebraicClosureCarrier] Ω) (w : Valuation Ω ℝ≥0) (x : Fin g → Φ)
    (h : LetIToAlgebraCondition_2 i (filterInProof_3 w l) x) : LetIToAlgebraCondition_2 (l.comp i) w (l ∘ x) := by
  intro P
  have hP := h P
  simp only [MvPolynomial.aeval_def, RingHom.algebraMap_toAlgebra] at hP ⊢
  rw [show MvPolynomial.eval₂ ((l.comp i : F →+* Ω)) (l ∘ x) P = l (MvPolynomial.eval₂ (i : F →+* Φ) x P) from
    (MvPolynomial.eval₂_comp_left (l : Φ →+* Ω) (i : F →+* Φ) x P).symm]
  exact hP

theorem isAlgebraicInProof_10 {κ : Type} [Field κ] (M P : Subfield κ) (N : IntermediateField P κ)
    (h : (M : Set κ) ⊆ N) {y : κ} (hy : IsAlgebraic M y) : IsAlgebraic N y := by
  letI : Algebra M N := RingHom.toAlgebra
    { toFun := fun a => ⟨a, h a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  haveI : IsScalarTower M N κ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hinj : Function.Injective (algebraMap M N) := fun a b hab =>
    Subtype.ext (congrArg (fun z : N => (z : κ)) hab)
  exact IsAlgebraic.extendScalars (R := M) (S := N) hinj hy

end FilterCondition_5

private theorem hprodAlgHom_2 (hC : ValuationFilterCondition_2.ValuationIsAlgebraicCondition) (hX : FilterCondition_5.SubfieldAlgebraicIndependent_5)
    (hR : FilterCondition_5.ValuationComapCondition_5) : FilterConditionFreeRingCondition_8 := by
  intro _ hprodInProof_6 hSubmoduleLeM hSubMemIdeal F E Ω _ _ _ _ _ _ b e s w hw g Φ _ _ i₁ i₂ c l u hprodImpl hl1Impl hl2Impl boundedDegree_144 hprodInProof_4 transcendentalAlgebraMap_9 hprodInProof_5
  have h1 : ∀ z, l (i₁ z) = e (u z) := fun z => AlgHom.congr_fun hl1Impl z
  have h2 : ∀ z, l (i₂ z) = b z := fun z => AlgHom.congr_fun hl2Impl z
  have hwl : AlgebraMapCondition_9 s (filterInProof_3 w l) := ⟨fun c => (congrArg w (l.commutes c)).trans (hw.1 c), fun x => hw.2 (l x)⟩
  obtain ⟨matrixInProof_55, hEqInProof_35⟩ := boundedDegree_144
  obtain ⟨inrInl, isPreconnectedInProof_12⟩ := hprodInProof_4
  have hBaseMembership : LetIToAlgebraCondition_2 e w (b ∘ matrixInProof_55) := (hSubmoduleLeM F E Ω b e s w hw transcendentalAlgebraMap_9).2.1 g matrixInProof_55 hEqInProof_35.algebraicIndependentIdentity
  have hInjectiveEqRingHom := (ValuationFilterCondition_2.letIToAlgebra_5 E Ω (e : E →+* Ω) w g (b ∘ matrixInProof_55) fun j => hEqInProof_35.frame.mem j).1 hBaseMembership
  have hCoeffMemSubring : LetIToAlgebraCondition_2 i₁ (filterInProof_3 w l) (c ∘ inrInl) :=
    (hSubmoduleLeM F F Φ c i₁ s (filterInProof_3 w l) hwl hprodInProof_5).2.1 g inrInl isPreconnectedInProof_12.algebraicIndependentIdentity
  have hInrInlIdentity : LetIToAlgebraCondition_2 (e.comp u) w ((l.comp c) ∘ inrInl) := hl1Impl ▸ FilterCondition_5.mvPolynomialAevalDef_2 i₁ l w _ hCoeffMemSubring
  have hCardLeG := (ValuationFilterCondition_2.letIToAlgebra_5 F Ω ((e.comp u) : F →+* Ω) w g ((l.comp c) ∘ inrInl)
    fun j => isPreconnectedInProof_12.frame.mem j).1 hInrInlIdentity
  have hRangeEqBy_21 : ValuationFilterCondition_2.subfieldResidueField w (Set.range ((e.comp u) : F →+* Ω)) ≤ ValuationFilterCondition_2.subfieldResidueField w (Set.range (e : E →+* Ω)) := by
    refine Subfield.closure_mono (Set.image_mono ?_)
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    exact ⟨⟨u z, rfl⟩, hz⟩
  have hFilterEqBy_12 : LeadInlCarrier s (filterInProof_3 w l) i₂ i₁ := by
    intro n x hx e'
    have hx' : ∀ cc : Fin n → AlgebraicClosureCarrier, w (b (∑ i, cc i • x i)) = Finset.univ.sup fun i => s.v (cc i) := fun cc => by
      rw [← h2]
      exact hx cc
    have h := transcendentalAlgebraMap_9 n x hx' (u ∘ e')
    show w (l (∑ i, i₂ (x i) * i₁ (e' i))) = Finset.univ.sup fun i => w (l (i₁ (e' i)))
    simp only [map_sum, map_mul, h1, h2]
    exact h
  have hEquivIdentity_3 : IsCompositumAlgebraMapCondition_2 i₂ i₁ := Dual.ValuationCondition_6.hcommUnionComm _ _ _ _ _ _ _ _ hprodImpl
  have hFilterEqBy_13 : ArithmeticAbelianHeightsCondition_42 s g (filterInProof_3 (filterInProof_3 w l) i₂) := by
    have e2 : filterInProof_3 (filterInProof_3 w l) i₂ = filterInProof_3 w b := by
      rw [← hl2Impl]
      rfl
    rw [e2]
    exact ⟨matrixInProof_55, hEqInProof_35⟩
  have hValuationIdentity := (hSubMemIdeal F F Φ i₂ i₁ s (filterInProof_3 w l) hwl g hEquivIdentity_3 hFilterEqBy_13 hFilterEqBy_12).1
  set S : Set Φ := i₂ '' {x | filterInProof_3 w l (i₂ x) ≤ 1} ∪ i₁ '' {x | filterInProof_3 w l (i₁ x) ≤ 1}
  have hIsIntegralEqBy_3 : ∀ y ∈ S, w (l y) ≤ 1 := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx
  set κ := IsLocalRing.ResidueField w.valuationSubring
  set carrierInProof_21 : Subfield κ := ValuationFilterCondition_2.subfieldResidueField w (Set.range ((e.comp u) : F →+* Ω))
  set M : IntermediateField carrierInProof_21 κ := IntermediateField.adjoin carrierInProof_21 (Set.range (ValuationFilterCondition_2.huHcard w ∘ b ∘ matrixInProof_55))
  have hSubfieldIdentity_5 : (Subfield.closure (Set.range (ValuationFilterCondition_2.huHcard w ∘ b ∘ matrixInProof_55)) : Set κ) ⊆ M :=
    (Subfield.closure_le (t := M.toSubfield)).2 (IntermediateField.subset_adjoin carrierInProof_21 _)
  have hsub : Subfield.closure (ValuationFilterCondition_2.huHcard w '' (l '' S)) ≤ (algebraicClosure M κ).toSubfield := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    show _ ∈ algebraicClosure M κ
    rw [mem_algebraicClosure_iff]
    rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [h2]
      exact FilterCondition_5.isAlgebraicInProof_10 _ carrierInProof_21 M hSubfieldIdentity_5 (hC F Ω b s w g matrixInProof_55 hEqInProof_35 x ((h2 x) ▸ hx))
    · rw [h1]
      have hHuHcardIdentity_2 : ValuationFilterCondition_2.huHcard w (e (u x)) ∈ carrierInProof_21 :=
        Subfield.subset_closure ⟨_, ⟨⟨x, rfl⟩, (h1 x) ▸ hx⟩, rfl⟩
      have toExtInProof_19 : ValuationFilterCondition_2.huHcard w (e (u x)) ∈ M := M.algebraMap_mem ⟨_, hHuHcardIdentity_2⟩
      exact isAlgebraic_algebraMap (⟨_, toExtInProof_19⟩ : M)
  have hIsAlgebraicIdentity_21 : ∀ j, IsAlgebraic M ((ValuationFilterCondition_2.huHcard w ∘ (l.comp c) ∘ inrInl) j) := fun j =>
    (mem_algebraicClosure_iff).1 (hsub (hR Φ Ω (l : Φ →+* Ω) w S hIsIntegralEqBy_3 hValuationIdentity (c (inrInl j)) (isPreconnectedInProof_12.frame.mem j)))
  have hRangeIdentity_35 := hX κ carrierInProof_21 (ValuationFilterCondition_2.subfieldResidueField w (Set.range (e : E →+* Ω))) g _ _ hRangeEqBy_21 hCardLeG hInjectiveEqRingHom hIsAlgebraicIdentity_21
  have hG : LetIToAlgebraCondition_2 e w ((l.comp c) ∘ inrInl) :=
    (ValuationFilterCondition_2.letIToAlgebra_5 E Ω (e : E →+* Ω) w g ((l.comp c) ∘ inrInl) fun j => isPreconnectedInProof_12.frame.mem j).2 hRangeIdentity_35
  exact hprodInProof_6 F E Ω (l.comp c) e s w hw g inrInl ⟨inrInl, isPreconnectedInProof_12⟩ hG

public theorem filterConditionSubfieldClosure : FilterConditionFreeRingCondition_8 :=
  hprodAlgHom_2 ValuationFilterCondition_2.haveICharZero_3 FilterCondition_5.algebraicIndependentMatroid_6 FilterCondition_5.subfieldClosure_11

end Arithmetic.AbelianHeights.SmoothPlaces
