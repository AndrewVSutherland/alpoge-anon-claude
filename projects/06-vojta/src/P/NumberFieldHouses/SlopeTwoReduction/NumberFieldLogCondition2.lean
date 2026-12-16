import P.AbcPolynomialMethod.AllDegreesAbc.RenameElimInr

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework MvPolynomial NumberField modularFormCard

def NumberFieldLogCondition_12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ)
    (U V : Fin s → 𝓞 F), 0 < J → Real.log (9 * finrankExp_3 F) ≤ J / 4 →
    (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, varLocalHeight (U j) ≤ varLocalHeight (z (u j)) + Real.log (9 * finrankExp_3 F) ∧
      varLocalHeight (V j) ≤ varLocalHeight (z (u j)) + Real.log (9 * finrankExp_3 F)) →
    ∀ l, varLocalHeight (elimInProof_25 z U V l) ≤ elimInProof_28 τ l * (2 * J) ∧ elimInProof_28 τ l ≤ 1 / 4

def NumberFieldMvPolynomialCondition_57 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (s k Q Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (U V m : Fin s → 𝓞 F), 1 ≤ k → Q' ≤ Q → 0 < J →
    (∀ i, TotalDegreeCoeffCondition k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j : Fin s, m j * z (u j) = U j * V j ∧ (Q' : ℝ) * varLocalHeight (m j) ≤ 2 * J) →
    ∀ i, TotalDegreeCoeffCondition (arithmeticAllDegreesForm_12 k) Q' (2 * J) (mvPolynomialInProof_129 ρ u m i) ∧ eval (elimInProof_25 z U V) (mvPolynomialInProof_129 ρ u m i) = 0

def NumberFieldLogCondition_11 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s k : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ)
    (γ : ℕ → ℝ) (M : 𝓞 F) (U V m : Fin s → 𝓞 F), 1 ≤ k → s ≤ k → 0 < J →
    k * Real.log (9 * finrankExp_3 F ^ 2) ≤ J →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (normFinrank (z (u j)) / J)) →
    M ≠ 0 → normFinrank M ≤ k * J →
    (∀ j : Fin s, m j ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U j : F) ≤ 3 * ‖φ (U j)‖) ∧
      normFinrank (z (u j)) ≤ normFinrank (U j) ∧ normFinrank (m j) ≤ Real.log (9 * finrankExp_3 F ^ 2)) →
    (∀ j < s, g j ≤ arithmeticAllDegreesForm_12 k ∧
      (∀ φ : F →+* ℂ, house ((elimInProof_25 z U V (inrInl_11 u s j) : 𝓞 F) : F) ≤
        3 * ‖φ ((elimInProof_25 z U V (inrInl_11 u s j) : 𝓞 F) : F)‖) ∧
      0 ≤ γ j / 2 ∧ γ j / 2 + 1 / (arithmeticAllDegreesForm_12 k : ℝ) ≤ g j * (normFinrank (elimInProof_25 z U V (inrInl_11 u s j)) / (2 * J))) ∧
    M * ∏ j, m j ≠ 0 ∧ normFinrank (M * ∏ j, m j) ≤ (arithmeticAllDegreesForm_12 k : ℝ) * (2 * J)

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
