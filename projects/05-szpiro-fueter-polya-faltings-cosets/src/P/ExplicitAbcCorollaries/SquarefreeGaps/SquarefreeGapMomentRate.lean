module
public import P.ExplicitAbcCorollaries.SquarefreeGaps.RangeFactorial

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open Filter Topology

def SquarefreeGapMomentRate (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a : ℕ) (A : ℝ), 0 < A → A ≤ a → ∃ L : ℝ, Tendsto (squarefreeGapMoment A) atTop (𝓝 L) ∧
    ∀ j N : ℕ, squarefreeGapRate c a j ≤ N → |squarefreeGapMoment A N - L| ≤ 1 / ((j : ℝ) + 1)

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
