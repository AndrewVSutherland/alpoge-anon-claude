module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.NthSquarefree

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement

def NaturalRadicalIocCondition (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ j n : ℕ, 1 ≤ n →
    (n : ℝ) ^ ((k : ℝ) - 1 - 1 / ((j : ℝ) + 1)) ≤
      (c k j : ℝ) * (naturalRadical (∏ m ∈ Finset.Ioc n (n + k), m) : ℝ)

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
