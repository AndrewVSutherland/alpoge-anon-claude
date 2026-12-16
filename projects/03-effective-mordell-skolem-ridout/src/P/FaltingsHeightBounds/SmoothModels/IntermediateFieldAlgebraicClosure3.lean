import P.FaltingsHeightBounds.SmoothModels.SmoothModel

namespace Arithmetic.AbelianHeights.SpaceAnalyticAtCondition
open AlgebraicGeometry NumberField Neron

def IntermediateFieldAlgebraicClosure_31 : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
  (A : AbelianVariety K), A.dim = g ∧ ∀ (L : Type) [Field L] [NumberField L] (a : K →+* L),
    ∃ (A' : AbelianVariety L) (ψ : A.functionField →+* A'.functionField) (𝒩 : SmoothModel A' (𝓞 L)),
      IsCompositum a (algebraMap K _) (algebraMap L _) ψ ∧ 𝒩.IsNeronInProof

end Arithmetic.AbelianHeights.SpaceAnalyticAtCondition
