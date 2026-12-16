module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.LiftCondition
public import P.VarietiesOverNumberFields.PlacesAndVarieties.IsTranscendenceBasisIdentity
public import P.VarietiesOverNumberFields.PlacesAndVarieties.ExistsArithmeticEffectiveForm

@[expose] public section
namespace Arithmetic.CompleteVarieties

theorem dimInProof_8 : LiftCondition_24 := by
  intro hK ofSymmApply finrankInProof_22 k _ _ V τ hτ
  obtain ⟨b⟩ := ofSymmApply k V.K V.dim (hK k V)
  obtain ⟨hT, aevalEqPolynomial, hderImpl⟩ := LiftCondition_24.isTranscendenceBasisIdentity b finrankInProof_22 τ hτ
  exact ⟨fun f => LiftCondition_24.existsArithmeticEffectiveForm hT f, aevalEqPolynomial, hderImpl⟩

end Arithmetic.CompleteVarieties
