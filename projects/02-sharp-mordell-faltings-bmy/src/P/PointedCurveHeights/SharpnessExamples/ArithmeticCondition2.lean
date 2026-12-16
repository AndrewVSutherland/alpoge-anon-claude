import P.PointedCurveHeights.SharpnessExamples.ArithmeticCondition

namespace Arithmetic.MilnorWood.SharpnessExamples

def GcdCondition_3 : Prop := ∀ n : ℕ, 0 < n → ∀ a < (1 : ℝ), ∀ b B, ¬ NumberFieldFinrankCondition_49 (2 * n + 1 - n.gcd 4) 1 a b B

def ArithmeticCondition_140 : Prop := ∀ g r : ℕ, 2 ≤ g → 2 ≤ r → ∀ b < (1 : ℝ), ∀ a B, ¬ NumberFieldFinrankCondition_49 g r a b B

end Arithmetic.MilnorWood.SharpnessExamples
