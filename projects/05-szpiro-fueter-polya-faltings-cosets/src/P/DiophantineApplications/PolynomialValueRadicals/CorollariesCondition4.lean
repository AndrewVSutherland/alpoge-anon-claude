module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.CorollariesCondition
public import P.DiophantineApplications.PolynomialValueRadicals.QualitativeNaturalAbcCondition

@[expose] public section

noncomputable section

namespace Corollaries

open Real Polynomial AbcStatement

def PrimeConditionCondition_27 : Prop :=
  ∃ η > (0 : ℝ), ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ m₁ m₂ m₃ : ℕ, x ≤ m₁ → m₁ < m₂ → m₂ < m₃ →
    (m₃ : ℝ) ≤ x + x ^ η → ¬ (IsPowerful (m₁ : ℤ) ∧ IsPowerful (m₂ : ℤ) ∧ IsPowerful (m₃ : ℤ))

def CastRingHomSeparableCondition_57 : Prop :=
  ∀ n : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree = n → ∀ rangeInProof_4 : ℝ, 2 ≤ rangeInProof_4 → (∀ i, |(f.coeff i : ℝ)| ≤ rangeInProof_4) → ∀ a b : ℤ, IsCoprime a b →
      rangeNatDegree f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε) ≤ rangeInProof_4 ^ A * |(rangeNatDegree f a b : ℝ)|

def CorollariesCondition_681 : Prop := AlgebraMapCondition_6.CastRingHomSeparableCondition_13 → PrimeConditionCondition_27

def CorollariesCondition_546 : Prop := AlgebraMapCondition_6.CastRingHomSeparableCondition_13 → CastRingHomSeparableCondition_57

end Corollaries
