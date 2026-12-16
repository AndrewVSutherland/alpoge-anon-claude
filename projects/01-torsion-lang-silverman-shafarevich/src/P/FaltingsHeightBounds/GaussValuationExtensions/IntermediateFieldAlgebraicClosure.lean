module
public import P.FaltingsHeightBounds.SmoothModels.SmoothModel

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open NumberField Module Neron

def IntermediateFieldAlgebraicClosure_14 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
  (m : TopFormModel K A.functionField A.dim), m.Regular → ∃ h : ℝ, m.eReal = (finrank ℚ K * h : ℝ) ∧
    ∀ H, (Eventually K A.functionField fun L' K' _ _ _ _ _ =>
      DegreeBelowInProof m (smoothMultipliers L' (𝓞 L') (m.algebraMapCoeff L' K')) H) → h ≤ H

end Arithmetic.AbelianHeights.Dual
