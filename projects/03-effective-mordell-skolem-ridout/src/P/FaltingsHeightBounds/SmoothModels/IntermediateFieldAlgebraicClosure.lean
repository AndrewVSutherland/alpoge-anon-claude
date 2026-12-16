module
public import P.FaltingsHeightBounds.SmoothModels.SmoothModel

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open AlgebraicGeometry NumberField Neron

def IntermediateFieldAlgebraicClosure_28 : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
  (A : AbelianVariety K), A.dim = g ∧ ∀ (L : Type) [Field L] [NumberField L] (a : K →+* L),
    ∃ (A' : AbelianVariety L) (ψ : A.functionField →+* A'.functionField) (𝒩 : SmoothModel A' (𝓞 L)),
      IsCompositum a (algebraMap K _) (algebraMap L _) ψ ∧ IsProper 𝒩.hom

end Arithmetic.AbelianHeights.Dual
