module
public import P.AbcPolynomialMethod.AbcStatements.SzpiroIndex
public import P.SzpiroConjecture.SzpiroFromAbc.QualitativeNaturalAbcCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real

def corollariesInProof_259 (C : ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ (3 * C (4 * n + 5) + 14) * (12 * n + 18) ^ 2

def NaturalInequalityAtCondition_19 : Prop :=
  ∀ C : ℕ → ℕ, WeierstrassCurveIsGloballyMinimal_13 C → ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (corollariesInProof_259 C n)

def ComputableCondition_99 : Prop := ∀ C : ℕ → ℕ, Computable C → Computable (corollariesInProof_259 C)

def WeierstrassCurveCurveAreaCondition_2 : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 →
    curveArea W ≤ 1152 * π * maxInProof_4 W ^ (-(1 / 6 : ℝ)) * (1 + log (maxInProof_4 W / ‖W.Δ‖))

def CoprimeWeierstrassCurveCondition_4 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ IsGloballyMinimal W ∧
      corollariesInProof_3 W ≤ 4 * naturalRadical (a * b * c) ∧
      log c ≤ (2 + η) * faltingsHeightInt W + (log 8 / 6 + (2 + η) *
        (1 / 2 * log (1152 * π) + η / (6 * (2 + η)) / 2 - 1 / 2 -
          1 / 2 * log (η / (6 * (2 + η)))))

def CorollariesCondition_135 : Prop := CoprimeWeierstrassCurveCondition → WeierstrassCurveMaxCondition_2 → WeierstrassCurveCurveAreaCondition_2 → CoprimeWeierstrassCurveCondition_4

def CorollariesCondition_217 : Prop := CoprimeWeierstrassCurveCondition_4 → NaturalInequalityAtCondition_19

end Corollaries
