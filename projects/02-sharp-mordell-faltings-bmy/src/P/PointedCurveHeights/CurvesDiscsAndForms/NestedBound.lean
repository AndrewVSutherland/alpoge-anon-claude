import P.PointedCurveHeights.CurvesDiscsAndForms.IsSmoothForm
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded

namespace Arithmetic.MilnorWood

def nestedBound (n : ℕ) : ℕ → ℕ := V.EffectiveForm.jump^[n] fun b => ack (4 * b + 21) (b + 5)

def PointHeightDiagonal : Prop := Computable (nestedBound 22) ∧
  ∀ s g : ℕ, 0 < g → g ≤ s → PointHeightAt g s (1 / (s + 1)) (nestedBound 22 s)

def ComputableCondition_102 : Prop := Computable (nestedBound 23) ∧
  ∀ s δ : ℕ, 3 ≤ δ → δ ≤ s → NumberFieldFinrankCondition_68 δ s (1 / (s + 1)) (nestedBound 23 s)

end Arithmetic.MilnorWood
