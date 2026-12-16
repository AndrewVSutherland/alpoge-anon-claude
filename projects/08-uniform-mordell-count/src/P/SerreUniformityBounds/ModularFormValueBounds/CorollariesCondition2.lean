module
public import P.SerreUniformityBounds.ModularFormValueBounds.CorollariesCondition3

@[expose] public section

noncomputable section

namespace Arithmetic.MvPolynomialIsHomogeneousCondition_7.BelowCondition

open AbcStatement Corollaries IsDedekindDomain NumberField Real Module

def NumberFieldHeightOneSpectrum_133 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)), y ^ 2 = x ^ 3 + a * x + b → Corollaries.ArithmeticCondition_36 (a : F) x y t →
    p.Prime → 5 ≤ p → v.valuation F (p : F) < 1 →
      (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → 0 < Corollaries.vAdd v (t i - t j) →
        0 < Corollaries.vAdd v (t j - t k) → (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) ∧
      (∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        0 < Corollaries.vAdd v (t i - t j) → 0 < Corollaries.vAdd v (t k - t l) →
          (p : ℤ) ∣ y ∧ (p : ℤ) ∣ a + 3 * x ^ 2)

def CorollariesCondition_619 : Prop := Corollaries.ArithmeticConditionCondition_6 → NumberFieldHeightOneSpectrum_133

def PrimeCondition_37 : Prop :=
  ∀ (a b x y : ℤ) (p : ℕ), p.Prime → y ^ 2 = x ^ 3 + a * x + b →
    ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) ∨ ((p : ℤ) ∣ y ∧ (p : ℤ) ∣ a + 3 * x ^ 2) →
      (p : ℤ) ^ 2 ∣ 4 * a ^ 3 + 27 * b ^ 2

def NumberFieldHeightOneSpectrum_119 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)), y ^ 2 = x ^ 3 + a * x + b → Corollaries.ArithmeticCondition_36 (a : F) x y t →
    p.Prime → 5 ≤ p → v.valuation F (p : F) < 1 → (p : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2 →
    ¬ (p : ℤ) ^ 2 ∣ 4 * a ^ 3 + 27 * b ^ 2 →
      ∃ j k : Fin 4, j ≠ k ∧ 2 * Corollaries.vAdd v (t j - t k) = Corollaries.vAdd v (p : F) ∧
        ∀ j' k' : Fin 4, j' ≠ k' → ¬ (j' = j ∧ k' = k) → ¬ (j' = k ∧ k' = j) →
          Corollaries.vAdd v (t j' - t k') = 0

def CorollariesPrimeConditionCondition : Prop :=
  Corollaries.ArithmeticConditionCondition_6 → CharZeroCorollariesCondition_4 → NumberFieldHeightOneSpectrum_133 → PrimeCondition_37 → NumberFieldHeightOneSpectrum_74 →
    NumberFieldHeightOneSpectrum_119

def NumberFieldHeightOneSpectrum_50 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (p : ℕ), p.Prime →
    v.valuation F (p : F) < 1 →
      Corollaries.vAdd v (p : F) =
        v.asIdeal.ramificationIdx ℤ

def NumberFieldIsGaloisCondition_55 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (v : HeightOneSpectrum (𝓞 F)) (p : ℕ),
    p.Prime → v.valuation F (p : F) < 1 →
      v.asIdeal.ramificationIdx ℤ ≤
        Nat.card {σ : F ≃ₐ[ℚ] F // ∀ z : 𝓞 F, v.valuation F (σ (z : F) - z) < 1}

def NumberFieldHeightOneSpectrum_134 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)) (j k : Fin 4), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → Corollaries.ArithmeticCondition_36 (a : F) x y t →
    IntermediateField.adjoin ℚ (Set.range t) = ⊤ → p.Prime → v.valuation F (p : F) < 1 → j ≠ k →
    (∀ j' k' : Fin 4, j' ≠ k' → ¬ (j' = j ∧ k' = k) → ¬ (j' = k ∧ k' = j) →
      Corollaries.vAdd v (t j' - t k') = 0) →
      Corollaries.vAdd v (p : F) ≤ 2

def CorollariesCondition_522 : Prop :=
  Corollaries.ArithmeticConditionCondition_6 → NumberFieldHeightOneSpectrum_50 → NumberFieldIsGaloisCondition_55 → NumberFieldHeightOneSpectrum_134

def CorollariesCondition_693 : Prop :=
  Corollaries.ArithmeticConditionCondition_6 → CharZeroCorollariesCondition_4 → NumberFieldHeightOneSpectrum_119 → NumberFieldHeightOneSpectrum_134 → Corollaries.NumberFieldHeightOneSpectrum_98

end Arithmetic.MvPolynomialIsHomogeneousCondition_7.BelowCondition
