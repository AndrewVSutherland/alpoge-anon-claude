import P.PointedCurveHeights.CurvesDiscsAndForms.Extend

noncomputable section
open NumberField Module
open scoped LaurentSeries
namespace Arithmetic.MilnorWood.SharpnessExamples

def NumberFieldFinrankCondition_49 (g r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E], finrank ℚ F ≤ r → ∀ (A : Subalgebra F F⸨X⸩) (S : Finset (FinitePlace F)), IsPointedCurve g A →
  (∀ w ∉ S, GoodReduction g A w.1) → ∀ m : ℕ, 0 < m → FormsLe m (extend A E) (m * finrank F E *
    (a * primeSum (S : Set (FinitePlace F)) + b * Real.log |(NumberField.discr F : ℝ)| + B))

theorem addIff_11 (g r : ℕ) (ε B : ℝ) : NumberFieldFinrankCondition_72 g r ε B ↔ NumberFieldFinrankCondition_49 g r (1 + ε) (1 + ε) B := by
  simp only [NumberFieldFinrankCondition_72, NumberFieldFinrankCondition_49, mul_add (1 + ε)]

def NumberFieldInjectiveCondition : Prop := ∀ a < (1 : ℝ), ∀ b B, ¬ NumberFieldFinrankCondition_49 2 1 a b B

def ArithmeticCondition_229 : Prop := ∀ b < (1 : ℝ), ∀ a B,
  ¬ NumberFieldFinrankCondition_49 2 2 a b B ∧ ∀ r, 2 ≤ r → ¬ NumberFieldFinrankCondition_49 (2 * r - 1) r a b B

end Arithmetic.MilnorWood.SharpnessExamples
