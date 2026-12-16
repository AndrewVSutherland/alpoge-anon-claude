module
public import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.SmoothModelIsProperCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open NumberField Neron

def IntermediateFieldAlgebraicClosure_30 : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
  (A : AbelianVariety K) (𝒩 : SmoothModel A (𝓞 K)), A.dim = g ∧ SurjectiveLocallyQuasiFinite 𝒩

end Arithmetic.AbelianHeights.SmoothPlaces
