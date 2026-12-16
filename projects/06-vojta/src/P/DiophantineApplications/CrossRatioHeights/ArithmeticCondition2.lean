module
public import P.DiophantineApplications.CrossRatioHeights.EncardCondition
public import P.DiophantineApplications.CrossRatioHeights.AbcStatementNumberFieldCondition
public import P.DiophantineApplications.CrossRatioHeights.NumberFieldLogHeightCondition
public import P.DiophantineApplications.CrossRatioHeights.NumberFieldFinrankCondition
public import P.DiophantineApplications.CrossRatioHeights.NumberFieldLiftConditionCondition
public import P.DiophantineApplications.CrossRatioHeights.FilterCondition

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def SizeCondition_4 {F : Type} [Field F] [NumberField F] {δ : ℕ} (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) : Prop :=
  f.TagMatrixIccData ∧ ∀ g M, f.ClosedConditionDimCondition_2 g M → g.TagMatrixIccData → f.size ≤ g.size

def MvPolynomialNumberFieldCondition_5 : Prop :=
  ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), IsWeightedHomogeneousCondition G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, FormCondition x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (finRotateInProof x) ≤ heightOneSpectrumValuation_5 x + ε * logHeightInProof_3 x + C * (1 + log |(discr F : ℝ)|)

def AbcStatementCondition_3 : Prop := AbcStatement.PairCondition_2 → MvPolynomialNumberFieldCondition_5

def NumberFieldSizeConditionCondition_4 : Prop :=
  ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ),
    SizeCondition_4 f → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.LiftCondition_2 (u i)) →
      (∀ s, FormCondition (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ logHeightInProof_3 (choice f u s)

def ArithmeticCondition_619 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ δ, 2 ≤ δ → ∃ B : ℕ, ∀ f : MvPolynomialIsHomogeneousAlgebraic_2 F δ, f.ProjectivizationLiftCondition B

def NumberFieldSizeConditionCondition_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∀ δ, 2 ≤ δ → ∃ B : ℕ, ∀ f : MvPolynomialIsHomogeneousAlgebraic_2 F δ, SizeCondition_4 f → f.ProjectivizationLiftCondition B) → ArithmeticCondition_619 F

def LiftConditionEncardCondition : Prop :=
  LiftCondition_113 → LiftConditionCondition → LiftCondition_118 → EncardCondition_4 → MvPolynomialNumberFieldCondition_5 → NumberFieldLogHeightCondition_12 →
    NumberFieldSizeConditionCondition_3 → NumberFieldLogHeightCondition_15 → NumberFieldLiftConditionCondition → NumberFieldSizeConditionCondition_4 → FilterCondition → NumberFieldFinrankCondition_21 →
      ∀ (F : Type) [Field F] [NumberField F], ArithmeticCondition_619 F

def ArithmeticCondition_678 : Prop := NumberFieldSizeConditionCondition_4 → UnivFilterCondition

end Arithmetic.PreperiodicPoints
