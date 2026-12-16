module
public import P.SzpiroConjecture.ManinConstantBounds.CorollariesCondition2
public import P.AbcPolynomialMethod.AbcStatements.SzpiroIndex

@[expose] public section

namespace Corollaries

open AbcStatement Real

def corollariesInProof_141 (c : ℕ) (P S : ℕ → ℕ) (n : ℕ) : ℕ :=
  80 * c ^ 2 * (72 * (n + 1) ^ 2) * P (3 * n + 2) * (S n + 1)

def corollariesLog (K : ℕ → ℕ) : ℕ → ℕ := corollariesInProof_141 logInProof_42 factorialInProof_74 (maxSzpiroIndex K)

def NaturalInequalityAtCondition_13 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → WeierstrassCurvePeriodPairCondition_18 (corollariesLog K)

def CorollariesCondition_148 : Prop :=
  ∀ (c : ℕ) (P S : ℕ → ℕ), WeierstrassCurveIsGloballyMinimal → WeierstrassCurveCondition → WeierstrassCurveCuspFormCondition → WeierstrassCurvePeriodPairCondition_7 c →
    CuspFormPeriodPairCondition → CuspFormCondition_3 P → WeierstrassCurvePeriodPairCondition_4 → WeierstrassCurveIsGloballyMinimal_6 S →
      WeierstrassCurvePeriodPairCondition_18 (corollariesInProof_141 c P S)

def ComputableFactorialCondition_4 : Prop :=
  Computable factorialInProof_8 ∧ Computable factorialInProof_74 ∧ Computable logFactorial_3 ∧
    ∀ K : ℕ → ℕ, Computable K → Computable (corollariesLog K)

end Corollaries
