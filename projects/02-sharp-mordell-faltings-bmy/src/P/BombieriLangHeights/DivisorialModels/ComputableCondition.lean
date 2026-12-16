import P.PointedCurveHeights.CurvesDiscsAndForms.AckCondition
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded

namespace Arithmetic.MilnorWood

def effectiveFormJump_6 : ℕ → ℕ := V.EffectiveForm.jump^[24] fun b => ack (4 * b + 21) (b + 5)

def ComputableCondition_49 : Prop :=
  Computable effectiveFormJump_6 ∧ ∀ g d : ℕ, d ≤ g → ArithmeticCondition_179 d g (1 / (g + 1)) (effectiveFormJump_6 g)

end Arithmetic.MilnorWood
