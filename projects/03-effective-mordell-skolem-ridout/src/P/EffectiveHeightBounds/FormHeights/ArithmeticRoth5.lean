module
public import P.EffectiveHeightBounds.FormHeights.NumberFieldLinearIndependent

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def arithmeticRoth_66 {F : Type} [Field F] (k : ℕ) (α : F) : Fin (k + 1) → F := fun j => α ^ (j : ℕ)

def supportInProof (k : ℕ) (P : Polynomial ℤ) : Fin (k + 1) → ℤ := fun j => P.coeff j

def NumberFieldFormHeightCondition_11 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (α : F), formHeight (arithmeticRoth_66 k α) ≤ k * formHeight ![α]

def PolynomialNatDegreeCondition_11 : Prop :=
  ∀ (F : Type) [Field F] (σ : F →+* ℂ) (k : ℕ) (α : F) (P : Polynomial ℤ), P.natDegree ≤ k →
    Polynomial.aeval (σ α) P = ∑ j, σ (arithmeticRoth_66 k α j) * (supportInProof k P j : ℂ)

def PolynomialNatDegreeCondition_13 : Prop :=
  ∀ (k : ℕ) (P : Polynomial ℤ), P ≠ 0 → P.natDegree ≤ k →
    1 ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure ∧
      arithmeticRoth_4 (supportInProof k P) ≤ 2 ^ k * (P.map (Int.castRingHom ℂ)).mahlerMeasure

def PolynomialNatDegreeCondition_17 : Prop :=
  ∀ (k : ℕ) (P : Polynomial ℤ), P.natDegree ≤ k → ∀ a β : ℂ, Polynomial.aeval β P = 0 →
    ‖Polynomial.aeval a P‖ ≤ ‖a - β‖ * 2 ^ k * max 1 ‖a‖ ^ k * (P.map (Int.castRingHom ℂ)).mahlerMeasure

def NumberFieldMaxCondition_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (α : F),
    max 1 ‖σ α‖ ≤ Real.exp ((Module.finrank ℚ F : ℝ) * formHeight ![α])

def PolynomialNatDegreeCondition_9 : Prop :=
  ∀ (k : ℕ) (P : Polynomial ℤ), P ≠ 0 → P.natDegree ≤ k → ∀ a b : ℂ, Polynomial.aeval a P = 0 →
    Polynomial.aeval b P = 0 → a ≠ b →
      Real.exp (-((k : ℝ) * (k + 2))) * (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (-(k : ℝ)) ≤ ‖a - b‖

def arithmeticRoth_48 (A : ℕ → ℕ → ℕ → ℕ) (k d t : ℕ) : ℕ := A (k + 1) d t * (k + 1) + k * d + 2 * k * (k + 2) + 1

end Arithmetic.Roth.Subspace
