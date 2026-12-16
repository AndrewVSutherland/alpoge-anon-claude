module
public import P.DiophantineApplications.SphereLatticePoints.CardConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.OrderLinearOrderCondition
open Arithmetic.IntegerPointCounting.Pair

def CardCondition_47 (m₀ : ℝ → ℕ) : Prop := ∀ δ > (0 : ℝ), ∀ m ≥ m₀ δ, ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, arithmeticInProof_14 x = m ∧ univGcd x = 1) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ i, ((x i - y i : ℤ) : ℝ) ^ 4 * (m : ℝ) ^ (4 * δ) ≤ m) → (S.card : ℝ) ≤ (m : ℝ) ^ δ

def factorialInProof_91 (m₀ : ℝ → ℕ) (ε : ℝ) : ℝ := 204 * factorialInProof_8 (ε / 8) * (2 * m₀ (ε / 8) + 1) ^ 3

def CardCondition_40 (K : ℕ → ℕ) : Prop := ∀ n m : ℕ, 0 < m → ∀ r ≥ (0 : ℝ), ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, arithmeticInProof_14 x = m) → (∀ x ∈ S, ∀ y ∈ S, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r) →
    (S.card : ℝ) ≤ K n * (m : ℝ) ^ (1 / (n + 1) : ℝ) * (1 + r ^ 2 / √(m : ℝ))

def CardConditionFactorialCondition_3 : Prop := DivisorsCardCondition_2 → IteratedPreimageCondition → ∀ m₀, CardCondition_47 m₀ → CardCondition_67 (factorialInProof_91 m₀)

def FactorialCardConditionCondition : Prop := ∀ m₀, CardCondition_67 (factorialInProof_91 m₀) → CardCondition_40 fun n => ⌈factorialInProof_91 m₀ (1 / (n + 1))⌉₊

theorem cardConditionGtFactorial (divisors : DivisorsCardCondition_2) (measurableSetLeVolume : IteratedPreimageCondition) (m₀ : ℝ → ℕ) (small : CardCondition_47 m₀)
    (jumpGt : CardConditionFactorialCondition_3) (relativeInequalityAt : FactorialCardConditionCondition) : CardCondition_40 fun n => ⌈factorialInProof_91 m₀ (1 / (n + 1))⌉₊ :=
  relativeInequalityAt m₀ (jumpGt divisors measurableSetLeVolume m₀ small)

end Arithmetic.IntegerPointCounting.OrderLinearOrderCondition
