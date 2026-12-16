import P.EffectiveFunctionFields.DivisorialForms.CutOutInWeight
import P.PointedCurveHeights.RootDifferenceHeights.LiftConditionCondition

noncomputable section

namespace Arithmetic.MilnorWood.TupleHeightInequality
open NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm CoversAndRothBounds

variable (G G' : ℕ → ℕ)

def FamNumberFieldCondition (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop := ∀ (g d : ℕ) (X : LocMeasureCondition d), X.FamImpl g X.y →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (d + 2) → F), Function.Injective y → Specialises X.y y →
    Exceptional (e g (finrank ℚ F)) (y ∘ X.T) ∨ (1 - 2 / (g + 1)) * (logHeight y / finrank ℚ F) ≤
      primeSum (finitePlace y) / finrank ℚ F + err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def ArithmeticCondition_195 : Prop := FamNumberFieldCondition (fun g r => G (g + r)) fun g r L => L / r + G (g + r)

def LogCondition_32 : Prop := FamNumberFieldCondition (fun g _ => G g) fun g r L => G g * (L / r + (1 + Real.log r) ^ G g)

def PrimeCharPCondition : Prop := ∀ (g d : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin (d + 2) → F), d + 2 ≤ g →
  Function.Injective y → y 0 = 0 → y 1 = 1 → ∃ (s : ℕ) (X : LocMeasureCondition d), g ≤ s ∧ G^[9] s ≤ G' g ∧ X.FamImpl s X.y ∧
    Specialises X.y y ∧ ¬ Exceptional (G^[9] s) (y ∘ X.T)

def ConeAnalyticOnNhdCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (y : Fin d → F), Function.Injective y →
  diffHeight y = 0 ∨ ∃ (d' : ℕ) (y' : Fin (d' + 2) → F), d = d' + 2 ∧ Function.Injective y' ∧ y' 0 = 0 ∧ y' 1 = 1 ∧
    finitePlace y' = finitePlace y ∧ diffHeight y ≤ logHeight y' + finrank ℚ F

def AbcRelativeFixedDegreeCondition : Prop := CharZeroMvPolynomialCondition_5 → MvPolynomialSpecialisesCondition → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 →
  ∀ G, ValuationCondition G → SizeCalculus.ModelCondition G → PrimeCharPCondition G (jump G)
def ValuationConditionLiftCondition_2 : Prop := NumberFieldFinitePlaceCondition → ConeAnalyticOnNhdCondition → ∀ G G₁ G', ValuationCondition G → Lift G₁ G' → PrimeCharPCondition G G₁ →
  ArithmeticCondition_195 G → ArithmeticCondition_3 NumberFieldFinrankCondition_157 G'
def ValuationConditionLiftCondition : Prop := NumberFieldFinitePlaceCondition → ConeAnalyticOnNhdCondition → ∀ G G₁ G', ValuationCondition G → Lift G₁ G' → PrimeCharPCondition G G₁ →
  LogCondition_32 G → ArithmeticCondition_3 (fun d _ => NumberFieldInjectiveCondition_5 d) G'

end Arithmetic.MilnorWood.TupleHeightInequality
