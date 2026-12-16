module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces.CoeffFrameCondition
open Dual IntermediateField Filter
open scoped NNReal

def ValuationCondition_27 : Prop := ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra AlgebraicClosureCarrier F] [Algebra AlgebraicClosureCarrier Ω] (s : FieldPointAbsoluteValueStrictData)
  (η : Valuation F ℝ≥0) (w₀ : Valuation Ω ℝ≥0) (a a' : F →ₐ[AlgebraicClosureCarrier] Ω) (g : ℕ) (t : Fin g → F), BijectiveOfRealCondition AlgebraicClosureCarrier t →
  ContinuousOnPtsCondition s.v η t → filterInProof_3 w₀ a = η → (∀ i, w₀ (a (t i) - a' (t i)) < 1) → ∀ f, ¬LetIToAlgebraCondition_2 a w₀ ![a' f]

def ValuationAdjoinCondition_2 : Prop := ∀ (Φ Ψ : Type) [Field Φ] [Field Ψ] [Algebra AlgebraicClosureCarrier Φ] [Algebra AlgebraicClosureCarrier Ψ]
  (W : Valuation Ψ ℝ≥0) (w : Valuation Φ ℝ≥0) (l l' : ℕ → Φ →ₐ[AlgebraicClosureCarrier] Ψ) (S : Set Φ), (∀ n, filterInProof_3 W (l n) = w) →
  (∀ n, filterInProof_3 W (l' n) = w) → adjoin AlgebraicClosureCarrier S = ⊤ →
  (∀ y ∈ S, ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop, W (l' n y - l n y) ≤ ε) →
    ∀ y, ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop, W (l' n y - l n y) ≤ ε

end Arithmetic.AbelianHeights.SmoothPlaces.CoeffFrameCondition
