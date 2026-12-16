import P.NumberFieldAbc.DenominatorBounds.StatePderiv
import P.NumberFieldAbc.DenominatorBounds.System

noncomputable section
namespace Arithmetic.TangentFormHeights
open IsWeightedHomogeneousLogHeightTheory AbcStatement NumberField Height MvPolynomial Module V V.valuationInProof

def ExplicitInequalitiesImpl : Prop := ∀ rangeMemNonunits 𝒟 e B C, MvPolynomialCardCondition_21 rangeMemNonunits 𝒟 e B C →
  NumberFieldMvPolynomialCondition_20 rangeMemNonunits 𝒟 (valuationIdentity_5 e) (lift e B) (lift e C) ∧
      NumberFieldMvPolynomialCondition_18 rangeMemNonunits 𝒟 (valuationIdentity_5 e) (lift e B) (lift e C)

end Arithmetic.TangentFormHeights
