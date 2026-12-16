import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc
import P.AbcPolynomialMethod.AbcStatements.Tower

namespace Arithmetic.RelativeForm
open NumberField Module AbcStatement

def RelativeAt (r n C E : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F],
  finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x + Real.log |(discr F : ℝ)| / finrank ℚ F) +
      C * (Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ E)

def RelativeAtTowerCondition : Prop := ∀ r n : ℕ, RelativeAt r n (tower 3 ((r + 3).factorial ^ (80 * (r + 1)) * (n + 2) ^ (r + 1)))
  (tower 2 ((r + 3).factorial ^ (80 * (r + 1)) * (n + 2) ^ (r + 1)))

end Arithmetic.RelativeForm
