module
public import P.SzpiroConjecture.MinimalDiscriminants.TwoCubic

@[expose] public section

namespace Corollaries

open AbcStatement Real

def weierstrassCurve_16 (a b : ℤ) : WeierstrassCurve ℤ :=
  { a₁ := 0, a₂ := b - a, a₃ := 0, a₄ := -(a * b), a₆ := 0 }

def CoprimeWeierstrassCurveCondition : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ IsGloballyMinimal W ∧
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        W.baseChange ℚ = C • (weierstrassCurve_16 a b).baseChange ℚ) ∧
      (c : ℤ) ^ 2 ≤ 2 * |W.c₄| ∧ corollariesInProof_3 W ≤ 4 * naturalRadical (a * b * c)

def CoprimeWeierstrassCurveCondition_3 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ IsGloballyMinimal W ∧
      (∃ C' : WeierstrassCurve.VariableChange ℚ,
        W.baseChange ℚ = C' • (weierstrassCurve_16 a b).baseChange ℚ) ∧
      corollariesInProof_3 W ≤ 4 * naturalRadical (a * b * c) ∧
      log c ≤ (2 + η) * faltingsHeightInt W + C

def CorollariesCondition_607 : Prop := CoprimeWeierstrassCurveCondition → WeierstrassCurveMaxCondition_2 → WeierstrassCurveCurveAreaCondition → CoprimeWeierstrassCurveCondition_3

def QualitativeNaturalAbcCondition_36 : Prop := CoprimeWeierstrassCurveCondition_3 → WeierstrassCurveIsGloballyMinimal_5 → QualitativeNaturalAbc

end Corollaries
