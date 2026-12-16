module
public import P.EffectiveHeightBounds.PrimrecPolynomials.ComputableCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

def ArithmeticAbelianHeightsCondition_178 : Prop :=
  ∀ T C : ℕ → ℕ, MvPolynomialAevalCondition_23 T C →
    PrimeSubfieldCondition_23 (dependentInProof_2 T) (dependentInProof T C)
      (fun _ _ => 0)

end Arithmetic.AbelianHeights
