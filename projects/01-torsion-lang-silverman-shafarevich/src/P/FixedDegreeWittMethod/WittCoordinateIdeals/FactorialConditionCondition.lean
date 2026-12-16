import P.FixedDegreeWittMethod.WittCoordinateIdeals.AbcRelativeFixedDegreeCondition

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps Arithmetic.RelativeForm
open AbcStatement (ht logarithmicRadical)

def NumberFieldFinrankCondition_214 (r n C B : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F]
  [NumberField F]
  [Algebra k F], finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x + Real.log |(discr F : ℝ)| / finrank ℚ F) + C *
      logFinrank B k

def FactorialCondition_16 : Prop := ∀ r n : ℕ,
  NumberFieldFinrankCondition_214 r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))
    (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))

def FactorialConditionCondition_14 : Prop := NumberFieldLogFinrankCondition → MonotoneConditionCondition → NumberFieldCardCondition_2 → (∀ d, NumberFieldHeightCondition_2 d (existsLogCard d
  3)) →
  NumberFieldFinrankCondition_26 → NumberFieldFinrankCondition_24 → FactorialCondition_16

theorem sharpInequalityFixedDegree_3 (h : FactorialCondition_16) : SharpInequalityFixedDegree := fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [logFinrank, cfInProof, discr_rat] using this

end Arithmetic.FixedDegree
