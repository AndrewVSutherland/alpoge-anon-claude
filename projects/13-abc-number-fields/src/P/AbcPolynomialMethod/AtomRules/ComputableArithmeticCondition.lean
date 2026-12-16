import P.AbcPolynomialMethod.AllDegreesAbc.ComputableMonotoneCondition

namespace Arithmetic.E.AtomRulesTheory
open ArithmeticProofFramework

def PrimeCondition_15 : Prop := ∀ (q : ℕ) (J : ℝ), q.Prime → 0 ≤ J → (q : ℝ) ≤ 2 * J ^ 10 → 0 < J

end Arithmetic.E.AtomRulesTheory
