module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open Dual IntermediateField
open scoped NNReal

namespace FilterAppendCondition

def AppendCondition_2 : Prop := ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra AlgebraicClosureCarrier F] [Algebra AlgebraicClosureCarrier E]
  [Algebra AlgebraicClosureCarrier Ω] (a : F →ₐ[AlgebraicClosureCarrier] Ω) (b : E →ₐ[AlgebraicClosureCarrier] Ω) (g g' : ℕ) (T : Fin g → F) (T' : Fin g' → E),
  IsCompositumAlgebraMapCondition_2 a b → BijectiveOfRealCondition AlgebraicClosureCarrier T → BijectiveOfRealCondition AlgebraicClosureCarrier T' → BijectiveOfRealCondition AlgebraicClosureCarrier (Fin.append (a ∘ T) (b ∘ T'))

def FilterAppendCondition_2 : Prop := ArithmeticAbelianHeightsCondition_281 fun F E _ _ _ _ _ _ _ a b s w => ∀ (g g' : ℕ) (T : Fin g → F)
  (T' : Fin g' → E), ValuationPlaceFrameData s (filterInProof_3 w b) T' → ContinuousOnPtsCondition s.v w (Fin.append (a ∘ T) (b ∘ T')) →
    LetIToAlgebraCondition_2 b w (a ∘ T)

end FilterAppendCondition
end Arithmetic.AbelianHeights.SmoothPlaces
