module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.ArithmeticLogDiscrCondition

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open NumberField

theorem arithmeticLogDiscr : ArithmeticLogDiscrCondition := by
  refine ⟨?_, fun b hb h => hb ?_⟩
  · simp [Arithmetic.modularFormCard.logDiscr]
  · have h' : ((b : 𝓞 ℚ) : ℚ) = 0 := by rw [h]; rfl
    exact_mod_cast h'

end Arithmetic.PolynomialAbcCorollaries
