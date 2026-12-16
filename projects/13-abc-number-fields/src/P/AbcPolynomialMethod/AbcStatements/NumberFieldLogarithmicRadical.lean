import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc
import P.AbcPolynomialMethod.AbcStatements.Tower

namespace Arithmetic.AllDegreesForm.BoundedDegree
open NumberField Module AbcStatement

def NumberFieldLogarithmicRadical_3 : Prop := ∀ (t : ℕ) (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  ht x ≤ (1 + 1 / ((t : ℝ) + 1)) * logarithmicRadical x + (tower 3 (2 ^ 13 * (t + 2)) : ℕ) *
    (Real.log |(discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ tower 2 (2 ^ 11 * (t + 2)))

end Arithmetic.AllDegreesForm.BoundedDegree
