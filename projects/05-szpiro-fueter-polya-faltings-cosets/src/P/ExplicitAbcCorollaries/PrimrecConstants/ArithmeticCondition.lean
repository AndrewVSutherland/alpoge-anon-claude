module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.NthSquarefree

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries

open AbcStatement Corollaries

def CardFactorialCondition_2 : Prop :=
  ∀ m : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ s : Finset ℕ, 2 ≤ s.card →
    ∏ a ∈ s, a = Nat.factorial n → ∃ a ∈ s, ∃ b ∈ s, a + m < b

def ArithmeticCondition_673 : Prop := PolynomialNatDegreeCondition_8 → CardFactorialCondition_2

end Arithmetic.IntegerAbcCorollaries
