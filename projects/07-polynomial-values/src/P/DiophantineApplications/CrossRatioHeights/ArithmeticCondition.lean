module
public import P.DiophantineApplications.CrossRatioHeights.Choice
public import P.DiophantineApplications.CrossRatioHeights.NumberFieldFinrankCondition

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def NumberFieldIntermediateField_15 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Set F), IntermediateField.adjoin ℚ S = ⊤ →
    ∃ T : Finset F, (T : Set F) ⊆ S ∧ T.card ≤ finrank ℚ F ∧ IntermediateField.adjoin ℚ (T : Set F) = ⊤

def CharZeroCardCondition_5 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (L : Finset (Fin n → K)), (∀ l ∈ L, l ≠ 0) → L.card ≤ N →
    ∃ c : Fin n → ℕ, (∀ i, c i ≤ N) ∧ ∀ l ∈ L, ∑ i, (c i : K) * l i ≠ 0

def NumberFieldIntermediateField_18 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (θ : F), (∀ σ τ : F →ₐ[ℚ] ℂ, σ θ = τ θ → σ = τ) →
    IntermediateField.adjoin ℚ {θ} = ⊤

def CharZeroTranscendentalCondition_9 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : Finset F), IntermediateField.adjoin ℚ (T : Set F) = ⊤ →
    ∃ c : F → ℕ, (∀ t, c t ≤ finrank ℚ F ^ 2) ∧ IntermediateField.adjoin ℚ {∑ t ∈ T, (c t : F) * t} = ⊤

def ArithmeticCondition_435 : Prop := CharZeroCardCondition_5 → NumberFieldIntermediateField_18 → CharZeroTranscendentalCondition_9

def NumberFieldIsIntegralCondition_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : F), IsIntegral ℤ α → IntermediateField.adjoin ℚ {α} = ⊤ →
    |(discr F : ℝ)| ≤ |((Algebra.discr ℚ (fun i : Fin (finrank ℚ F) => α ^ (i : ℕ)) : ℚ) : ℝ)|

def NumberFieldLogCondition_24 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : F),
    log |((Algebra.discr ℚ (fun i : Fin (finrank ℚ F) => α ^ (i : ℕ)) : ℚ) : ℝ)| ≤
      2 * ((finrank ℚ F : ℝ) - 1) * logHeight₁ α + (finrank ℚ F : ℝ) ^ 2 * log 2

def ArithmeticCondition_83 : Prop := NumberFieldIntermediateField_15 → CharZeroTranscendentalCondition_9 → NumberFieldIsIntegralCondition_4 → NumberFieldLogCondition_24 → NumberFieldFinrankCondition_15

end Arithmetic.PreperiodicPoints
