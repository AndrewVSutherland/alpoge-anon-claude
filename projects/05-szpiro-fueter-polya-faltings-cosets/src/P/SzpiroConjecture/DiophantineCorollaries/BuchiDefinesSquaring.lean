module
public import P.DiophantineApplications.ConsecutiveSquareValues.IsBuchiSequence

@[expose] public section

namespace Corollaries

def BuchiBound (M₀ : ℕ) : Prop :=
  ∀ M : ℕ, M₀ ≤ M → ∀ x : ℕ → ℤ,
    (∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) →
      ∃ c : ℤ, ∀ i : ℕ, i < M → x i ^ 2 = ((i : ℤ) + c) ^ 2

def BuchiDefinesSquaring (M₀ : ℕ) : Prop :=
  ∀ M : ℕ, M₀ ≤ M → ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, IsBuchiSequence M x u ∧ u 0 = y

def BuchiDefinesProduct (M : ℕ) : Prop :=
  ∀ x y z : ℤ, x * y = z ↔ ∃ u v w : ℕ → ℤ, IsBuchiSequence M (x + y) u ∧
    IsBuchiSequence M x v ∧ IsBuchiSequence M y w ∧ u 0 = v 0 + w 0 + 2 * z

def MaxCondition_30 : Prop :=
  ∀ M₁ : ℕ, BuchiBound M₁ → BuchiDefinesSquaring (max M₁ 2)

def MaxCondition_21 : Prop :=
  ∀ M₁ : ℕ, BuchiBound M₁ → BuchiDefinesProduct (max M₁ 2)

def CorollariesCondition_102 : Prop :=
  ∀ M₀ : ℕ, BuchiDefinesSquaring M₀ → BuchiDefinesProduct M₀

end Corollaries
