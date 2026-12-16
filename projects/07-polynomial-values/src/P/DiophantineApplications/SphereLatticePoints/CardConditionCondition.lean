module
public import P.DiophantineApplications.SphereLatticePoints.NcardConditionCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.OrderLinearOrderCondition
open Arithmetic.IntegerPointCounting.Pair

def CardCondition_67 (C : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ n : ℕ, 0 < n → ∀ r ≥ (0 : ℝ), ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, arithmeticInProof_14 x = n) → (∀ x ∈ S, ∀ y ∈ S, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r) →
    (S.card : ℝ) ≤ C ε * (n : ℝ) ^ ε * (1 + r ^ 2 / √(n : ℝ))

def CardCondition_71 : Prop := ∀ δ > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, arithmeticInProof_14 x = m ∧ univGcd x = 1) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ i, ((x i - y i : ℤ) : ℝ) ^ 4 * (m : ℝ) ^ (4 * δ) ≤ m) → (S.card : ℝ) ≤ (m : ℝ) ^ δ

def IteratedPreimageCondition : Prop := ∀ (m : ℕ) (ρ : ℝ), 0 < ρ → ∃ iteratedPreimage : (Fin 3 → ℤ) → Fin 3 × Bool × ℤ × ℤ,
  (∀ x y : Fin 3 → ℤ, arithmeticInProof_14 x = m → arithmeticInProof_14 y = m → iteratedPreimage x = iteratedPreimage y → ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ 4 * ρ) ∧
    ∀ (r : ℝ) (S : Finset (Fin 3 → ℤ)), 0 ≤ r → (∀ x ∈ S, arithmeticInProof_14 x = m) →
      (∀ x ∈ S, ∀ y ∈ S, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r) → ((S.image iteratedPreimage).card : ℝ) ≤ 6 * (r / ρ + 2) ^ 2

def CardConditionCondition_37 : Prop := DivisorsCardCondition_2 → IteratedPreimageCondition → CardCondition_71 → ∃ C : ℝ → ℝ, CardCondition_67 C

theorem existsCardCondition (divisors : DivisorsCardCondition_2) (measurableSetLeVolume : IteratedPreimageCondition) (small : CardCondition_71) (linearIndependentInProof : CardConditionCondition_37) :
    ∃ C : ℝ → ℝ, CardCondition_67 C :=
  linearIndependentInProof divisors measurableSetLeVolume small

end Arithmetic.IntegerPointCounting.OrderLinearOrderCondition
