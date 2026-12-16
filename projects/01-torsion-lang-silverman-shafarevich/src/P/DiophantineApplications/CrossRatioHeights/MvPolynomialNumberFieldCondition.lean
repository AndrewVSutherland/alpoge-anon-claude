module
public import P.DiophantineApplications.CrossRatioHeights.ArithmeticCondition2
public import P.DiophantineApplications.CrossRatioHeights.NumberFieldFinrankCondition
public import P.DiophantineApplications.CrossRatioHeights.AbcStatementNumberFieldCondition
public import P.DiophantineApplications.CrossRatioHeights.NumberFieldLogHeightCondition
public import P.DiophantineApplications.CrossRatioHeights.NumberFieldLiftConditionCondition
public import P.DiophantineApplications.CrossRatioHeights.FilterCondition

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints.ExplicitInequalitiesImpl

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def NumberFieldSizeCondition_4 (C : ℕ → ℕ) : Prop :=
  ∀ δ : ℕ, 2 ≤ δ → ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ)
    (x : Fin (δ ^ j) → Fin 2 → F), FormCondition x → (∀ i, f.LiftCondition_2 (x i)) →
      heightOneSpectrumValuation_5 x ≤ (C δ : ℝ) * ((δ ^ j : ℕ) : ℝ) * j * f.size

def NumberFieldLogHeightCondition_22 (C : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ (F : Type) [Field F] [NumberField F] (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (x : Fin 2 → F),
    f.LiftCondition_2 x → logHeight x ≤ (C δ : ℝ) * f.size

def NumberFieldFinrankCondition_186 (C : ℕ → ℕ) : Prop :=
  ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) → IntermediateField.adjoin ℚ S = ⊤ →
      log |(discr F : ℝ)| ≤ (C d : ℝ) * J

def NumberFieldFinrankCondition_99 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d J : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {t : F | logHeight₁ t ≤ J}.encard ≤ B d J

def NumberFieldLogHeightCondition_24 (C : ℕ → ℕ) : Prop :=
  ∀ k, 13 ≤ k → ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F), FormCondition x →
    logHeightInProof_3 x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (finRotateInProof x) - heightOneSpectrumValuation_5 x) +
      10 * k ^ 2 * heightOneSpectrumValuation_5 x + (C k : ℝ) * finrank ℚ F

def NumberFieldFinrankCondition_48 (n : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ),
    f.SubMatrixLowRelEqCases → (finrank ℚ F : ℝ) ≤ 1 / ((n δ : ℝ) + 1) * f.size → ∀ u : Fin k → Fin 2 → F,
      (∀ i, f.LiftCondition_2 (u i)) → (∀ s, FormCondition (choice f u s)) →
        ∃ s, 1 / ((n δ : ℝ) + 1) * k ^ 4 * f.size ≤ logHeightInProof_3 (choice f u s)

def NumberFieldSizeConditionCondition_5 (n : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ),
    SizeCondition_4 f → (finrank ℚ F : ℝ) ≤ 1 / ((n δ : ℝ) + 1) * f.size → ∀ u : Fin k → Fin 2 → F,
      (∀ i, f.LiftCondition_2 (u i)) → (∀ s, FormCondition (choice f u s)) →
        ∃ s, 1 / ((n δ : ℝ) + 1) * k ^ 4 * f.size ≤ logHeightInProof_3 (choice f u s)

def MvPolynomialNumberFieldCondition_12 (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ δ, 1 ≤ δ → ∀ k E e, e ≤ E → ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, IsWeightedHomogeneousCondition G e →
    ∀ (F : Type) [Field F] [NumberField F] (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ), ¬ f.ProjectivizationLiftCondition (B δ k E) → ∃ u : Fin k → Fin 2 → F,
      (∀ i, f.LiftCondition_2 (u i)) ∧ ∀ s, FormCondition (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0

def rangeInProof_13 (B : ℕ → ℕ → ℕ) (δ d : ℕ) : ℕ := 2 * δ + 3 + ∑ d' ∈ Finset.range (d + 1), B δ d'

def NumberFieldFinrankCondition_199 : Prop :=
  ∀ B : ℕ → ℕ → ℕ, (∀ δ, 2 ≤ δ → ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : MvPolynomialIsHomogeneousAlgebraic_2 F δ, f.SubMatrixLowRelEqCases → f.ProjectivizationLiftCondition (B δ d)) →
  ∀ δ, 2 ≤ δ → ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : MvPolynomialIsHomogeneousAlgebraic_2 F δ, f.ProjectivizationLiftCondition (rangeInProof_13 B δ d)

def NumberFieldSizeConditionCondition_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ),
    (∀ δ, 2 ≤ δ → ∀ f : MvPolynomialIsHomogeneousAlgebraic_2 F δ, SizeCondition_4 f → f.ProjectivizationLiftCondition (B δ)) →
      ∀ δ, 2 ≤ δ → ∀ f : MvPolynomialIsHomogeneousAlgebraic_2 F δ, f.ProjectivizationLiftCondition (B δ + 2)

def MvPolynomialNumberFieldCondition_6 (E C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ k, 4 ≤ k → ∀ d n, ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ), e ≤ E k d n ∧ IsWeightedHomogeneousCondition G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, FormCondition x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (finRotateInProof x) ≤ heightOneSpectrumValuation_5 x + 1 / ((n : ℝ) + 1) * logHeightInProof_3 x + log |(discr F : ℝ)| +
          (C k d n : ℝ)

def MvPolynomialNumberFieldCondition_9 (E C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ k, 4 ≤ k → ∀ d n, ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ), e ≤ E k d n ∧ IsWeightedHomogeneousCondition G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, FormCondition x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (finRotateInProof x) ≤ heightOneSpectrumValuation_5 x + 1 / ((n : ℝ) + 1) * logHeightInProof_3 x +
          (C k d n : ℝ) * (1 + log |(discr F : ℝ)|)

end Arithmetic.PreperiodicPoints.ExplicitInequalitiesImpl
