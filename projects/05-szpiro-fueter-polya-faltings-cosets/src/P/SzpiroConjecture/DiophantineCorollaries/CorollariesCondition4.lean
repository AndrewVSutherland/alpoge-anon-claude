module
public import P.DiophantineApplications.AbcStatementSettings.NoVanishingSubsum

@[expose] public section

namespace Corollaries

open AbcStatement

def digitsFilter (g N : ℕ) : ℕ := ((Nat.digits g N).filter (· ≠ 0)).length

def CoprimeDigitsFilterCondition_2 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k : ℕ, ∃ κ C : ℝ, ∀ N : ℕ, 0 < N → N.Coprime g →
    digitsFilter g N ≤ k → (N : ℝ) ≤ C * (naturalRadical N : ℝ) ^ κ

def CorollariesCondition_606 : Prop := CorollariesCondition_249 → CoprimeDigitsFilterCondition_2

def CoprimeDigitsFilterCondition_3 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k : ℕ, ∃ Q : ℕ, ∀ N y q : ℕ, N.Coprime g → digitsFilter g N ≤ k →
    2 ≤ y → N = y ^ q → q ≤ Q

def CorollariesCondition_694 : Prop := CorollariesCondition_249 → CoprimeDigitsFilterCondition_3

def CoprimeDigitsFilterCondition : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → N.Coprime g →
    digitsFilter g N ≤ k → ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ c * Real.log N ≤ p

def CorollariesCondition_605 : Prop := CorollariesCondition_249 → CoprimeDigitsFilterCondition

def CardDigitsFilterCondition : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ N : ℕ, ∃ (E : Finset ℕ) (d : ℕ → ℕ), E.card = digitsFilter g N ∧
    (∀ i ∈ E, 0 < d i ∧ d i < g) ∧ N = ∑ i ∈ E, d i * g ^ i

def CorollariesCondition_622 : Prop := CorollariesCondition_249 → CardDigitsFilterCondition → CoprimeDigitsFilterCondition_2

def CorollariesCondition_563 : Prop := CoprimeDigitsFilterCondition_2 → CoprimeDigitsFilterCondition_3

def CorollariesCondition_703 : Prop := CoprimeDigitsFilterCondition_2 → CoprimeDigitsFilterCondition

end Corollaries
