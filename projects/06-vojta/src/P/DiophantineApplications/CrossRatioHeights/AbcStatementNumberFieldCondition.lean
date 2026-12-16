module
public import P.DiophantineApplications.CrossRatioHeights.Choice

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def MvPolynomialNumberFieldCondition_2 : Prop :=
  ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), IsWeightedHomogeneousCondition G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, FormCondition x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (finRotateInProof x) ≤ heightOneSpectrumValuation_5 x + ε * logHeightInProof_3 x + log |(discr F : ℝ)| + C

def AbcStatementNumberFieldCondition : Prop := AbcStatement.PairCondition_3 → MvPolynomialNumberFieldCondition_2

end Arithmetic.PreperiodicPoints
