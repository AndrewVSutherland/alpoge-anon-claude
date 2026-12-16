module
public import P.DiophantineApplications.CurveFunctionFields.CosSinDistCondition
public import P.DiophantineApplications.CurveFunctionFields.ArithmeticCondition6
public import P.DiophantineApplications.CrossRatioHeights.NumberFieldFinrankCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open NumberField Height Module

def NormedAddCommGroupInnerProduct_3 : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n : ℕ, ∀ (F : Type) [Field F] [CharZero F] (K : Type) [Field K]
  [Algebra F K], IntermediateFieldTrdegClosedTrdeg F K → genusImpl F K = g → ∃ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), IdealMvPolynomialCutMoveData F K n t y c

def FinrankIntermediateFieldCondition_2 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (n : ℕ) (t y : K)
  (c : Fin (n + 1) × Fin (n + 1) → F), IdealMvPolynomialCutMoveData F K n t y c → finrank (IntermediateField.adjoin F {t}) K ≤ n

def NumberFieldCondition_57 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (n n' : ℕ) (h : ℝ),
  n ≤ n' → MvPolynomialAlgebraicClosure F K n h → MvPolynomialAlgebraicClosure F K n' h

def NumberFieldFinrankCondition_359 (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ d ∈ 𝒟, ∃ C : ℝ, 0 ≤ C ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    IntermediateFieldTrdegClosedTrdeg F K → genusImpl F K = g → ∀ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), IdealMvPolynomialCutMoveData F K n t y c →
      {O ∈ valuationSubringInProof_22 F K | ¬ ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
        logHeight₁ a ≤ A * (logHeight c + d + C * (1 + Real.log |(discr F : ℝ)|))}.encard ≤ N

def NumberFieldFinrankCondition_320 (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η → ∃ N : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    IntermediateFieldTrdegClosedTrdeg F K → genusImpl F K = g → ∀ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), IdealMvPolynomialCutMoveData F K n t y c →
      ∀ J : ℝ, logHeight c ≤ J →
        (N : ℕ∞) < {O ∈ valuationSubringInProof_22 F K | ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
          logHeight₁ a ≤ A * J}.encard →
        MvPolynomialAlgebraicClosure F K n₀ (η * J + C * (1 + Real.log |(discr F : ℝ)|))

def TranscendentalFinrankCondition_2 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], IntermediateFieldTrdegClosedTrdeg F K →
  ∀ (t : K) (n : ℕ), Transcendental F t → finrank (IntermediateField.adjoin F {t}) K ≤ n → ∀ Z : Set F,
    {O ∈ valuationSubringInProof_22 F K | ∃ a ∈ Z, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}.encard ≤ n * Z.encard

def ArithmeticCondition_496 : Prop := TranscendentalValuationCondition → TranscendentalFinrankCondition_2

def CoreCondition_5 : Prop := NormedAddCommGroupInnerProduct_3 → FinrankIntermediateFieldCondition_2 → NumberFieldCondition_57 → TranscendentalFinrankCondition_2 → Arithmetic.PreperiodicPoints.NumberFieldFinrankCondition_21 →
  (∀ d : ℕ, NumberFieldFinrankCondition_359 {d}) → (∀ d : ℕ, NumberFieldFinrankCondition_320 {d}) → NumberFieldWeierstrassCurveCondition_5

def UnivCondition_10 : Prop := NormedAddCommGroupInnerProduct_3 → NumberFieldCondition_57 → NumberFieldFinrankCondition_359 Set.univ → NumberFieldFinrankCondition_320 Set.univ → NumberFieldSmoothCurveCondition_7

end Arithmetic.CurveFunctionFields
