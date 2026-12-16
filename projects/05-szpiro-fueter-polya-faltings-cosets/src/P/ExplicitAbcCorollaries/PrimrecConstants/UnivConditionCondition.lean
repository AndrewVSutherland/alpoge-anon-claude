module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.NthSquarefree
public import P.DiophantineApplications.AbcStatementSettings.NoVanishingSubsum

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries

open AbcStatement Corollaries

def ArithmeticCondition_501 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a b a' b' : ℕ, a ≤ b → a' ≤ b' →
    a ^ N + b ^ N = a' ^ N + b' ^ N → a = a' ∧ b = b'

def UnivConditionCondition_4 : Prop := UnivCondition_9 → ArithmeticCondition_501

end Arithmetic.IntegerAbcCorollaries
