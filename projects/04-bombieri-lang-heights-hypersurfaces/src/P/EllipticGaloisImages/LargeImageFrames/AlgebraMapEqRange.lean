module
public import P.EllipticGaloisImages.LargeImageFrames.Frame

@[expose] public section

namespace Corollaries.LargeModPImage


theorem algebraMapEqRange {M : Type} [Field M] [NumberField M] (κ : M →+* ℂ)
    (S : Set ℂ) (hS : S.Finite) (hIsRatBound : ∀ s ∈ S, IsAlgebraic ℚ s) :
    ∃ (M' : Type) (_ : Field M') (_ : NumberField M') (_ : Algebra M M') (κ' : M' →+* ℂ),
      κ'.comp (algebraMap M M') = κ ∧ S ⊆ Set.range κ' := by
  set E : IntermediateField ℚ ℂ := κ.toRatAlgHom.fieldRange ⊔ IntermediateField.adjoin ℚ S
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ κ.toRatAlgHom.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField κ.toRatAlgHom).toLinearEquiv
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin fun s hs => (hIsRatBound s hs).isIntegral
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup _ _
  have : NumberField E := ⟨⟩
  have algebraMapK : ∀ x : M, κ x ∈ E := fun x => le_sup_left (a := κ.toRatAlgHom.fieldRange) ⟨x, rfl⟩
  let _ : Algebra M E := (κ.codRestrict E algebraMapK).toAlgebra
  refine ⟨E, inferInstance, inferInstance, inferInstance, E.val.toRingHom, ?_, ?_⟩
  · ext x
    rfl
  · intro s hs
    exact ⟨⟨s, le_sup_right (a := κ.toRatAlgHom.fieldRange) (IntermediateField.subset_adjoin ℚ S hs)⟩, rfl⟩

end Corollaries.LargeModPImage
