import P.AbcPolynomialMethod.AllDegreesAbc.ComputableMonotoneCondition

namespace Arithmetic.E.AtomRulesTheory
open ArithmeticProofFramework

def ArithmeticRulesCondition_2 : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  T.ArithmeticBoundConditionCondition → 0 < J → Arithmetic.E.AdmLogSmallRulesData T Q J q y e → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
    0 ≤ Arithmetic.intLogHeight (y r.z f.ϖ) / J ∧ Arithmetic.intLogHeight (y r.z f.ϖ) / J ≤ 1

def PrimeCondition_15 : Prop := ∀ (q : ℕ) (J : ℝ), q.Prime → 0 ≤ J → (q : ℝ) ≤ 2 * J ^ 10 → 0 < J

def ComputableArithmeticCondition_2 : Prop := ∀ D P : ℕ → ℕ, Computable D → Computable P → Computable (Arithmetic.E.constantM D P)

end Arithmetic.E.AtomRulesTheory
