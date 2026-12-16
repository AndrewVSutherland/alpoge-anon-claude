module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm.DualEqOfEqOnOfFieldClosureEqTopTheory
open Arithmetic.AbelianHeights.Neron Arithmetic.AbelianHeights.Dual Arithmetic.AbelianHeights.SmoothPlaces

theorem algebraicIndependent_43 {E K A : Type} [CommRing E] [CommRing K] [CommRing A] [Algebra E A]
    [Algebra K A] (g : E →+* K) (hg : Function.Injective g) (hc : (algebraMap K A).comp g = algebraMap E A)
    {ι : Type} {t : ι → A} (h : AlgebraicIndependent K t) : AlgebraicIndependent E t := by
  rw [algebraicIndependent_iff] at h ⊢
  intro p hp
  have hm : MvPolynomial.map g p = 0 := h _ (by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hc, ← MvPolynomial.aeval_def]
    exact hp)
  exact MvPolynomial.map_injective g hg (by rw [hm, map_zero])

variable [Algebra AlgebraicClosureCarrier ℂ]

theorem letIInProof_22 {E : Type} [Field E] (f : E →+* ℂ) (B : IntermediateField AlgebraicClosureCarrier ℂ)
    (hf : ∀ e, f e ∈ B) {ι : Type} {t : ι → ℂ} (h : AlgebraicIndependent B t) :
    letI := f.toAlgebra; AlgebraicIndependent E t := by
  let := f.toAlgebra
  exact algebraicIndependent_43 (f.codRestrict B hf) (f.codRestrict B hf).injective (by ext; rfl) h

theorem algebraicIndependentIntermediate {ι : Type} {t : ι → ℂ} (h : AlgebraicIndependent AlgebraicClosureCarrier t) :
    AlgebraicIndependent (⊥ : IntermediateField AlgebraicClosureCarrier ℂ) t := by
  refine algebraicIndependent_43 (IntermediateField.botEquiv AlgebraicClosureCarrier ℂ).toRingEquiv.toRingHom
    (IntermediateField.botEquiv AlgebraicClosureCarrier ℂ).injective ?_ h
  ext x
  obtain ⟨c, rfl⟩ := (IntermediateField.botEquiv AlgebraicClosureCarrier ℂ).symm.surjective x
  simp [IntermediateField.botEquiv_symm, ← IsScalarTower.algebraMap_apply]

omit [Algebra AlgebraicClosureCarrier ℂ] in
theorem algebraMapMemIntermediateField {F Φ Ω : Type} [Field F] [Field Φ] [Field Ω] [Algebra AlgebraicClosureCarrier F] [Algebra AlgebraicClosureCarrier Φ]
    [Algebra AlgebraicClosureCarrier Ω] (i₁ i₂ : F →ₐ[AlgebraicClosureCarrier] Φ) (l : Φ →ₐ[AlgebraicClosureCarrier] Ω)
    (h : IntermediateField.adjoin AlgebraicClosureCarrier (Set.range i₁ ∪ Set.range i₂) = ⊤) (y : Φ) :
    l y ∈ IntermediateField.adjoin AlgebraicClosureCarrier (Set.range (l.comp i₁) ∪ Set.range (l.comp i₂)) := by
  have hle : IntermediateField.adjoin AlgebraicClosureCarrier (Set.range i₁ ∪ Set.range i₂) ≤
      (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range (l.comp i₁) ∪ Set.range (l.comp i₂))).comap l := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨x, rfl⟩)
  exact hle (h ▸ IntermediateField.mem_top : y ∈ IntermediateField.adjoin AlgebraicClosureCarrier (Set.range i₁ ∪ Set.range i₂))

theorem functionFieldDim (h₀ : IsAlgClosedIsSeparableCondition) {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] {g : ℕ}
    {T : Fin g → F} (hT : BijectiveOfRealCondition AlgebraicClosureCarrier T) (b b' : F →ₐ[AlgebraicClosureCarrier] ℂ)
    (h : letI := (b' : F →+* ℂ).toAlgebra; AlgebraicIndependent F (b ∘ T)) : LetIToAlgebraCondition b b' := by
  let := (b' : F →+* ℂ).toAlgebra
  have : IsScalarTower AlgebraicClosureCarrier F ℂ := IsScalarTower.of_algebraMap_eq fun c => (b'.commutes c).symm
  have : FiniteDimensional (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range T)) F := hT.2
  exact h₀ AlgebraicClosureCarrier F F ℂ b g T inferInstance h

end Arithmetic.AbelianHeights.RelativeForm.DualEqOfEqOnOfFieldClosureEqTopTheory
