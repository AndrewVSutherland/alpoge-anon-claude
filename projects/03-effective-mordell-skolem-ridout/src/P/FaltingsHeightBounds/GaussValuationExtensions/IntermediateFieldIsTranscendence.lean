module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
namespace CountableRangeCondition

def IntermediateFieldIsTranscendence : Prop := ∀ [Algebra AlgebraicClosureCarrier ℂ] (A A' : IntermediateField AlgebraicClosureCarrier ℂ) (φ : A ≃ₐ[AlgebraicClosureCarrier] A') (ι κ : Type)
  (v : ι → ℂ) (w : κ → ℂ), IsTranscendenceBasis A v → IsTranscendenceBasis A' w → ∀ e : ι ≃ κ,
    ∃ σ : ℂ ≃ₐ[AlgebraicClosureCarrier] ℂ, (∀ x : A, σ x = φ x) ∧ ∀ l, σ (v l) = w (e l)

end CountableRangeCondition
end Arithmetic.AbelianHeights.Dual
