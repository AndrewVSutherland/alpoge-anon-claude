module

public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.CorollariesCondition

@[expose] public section

namespace Corollaries

theorem htailInProof : CorollariesCondition_144 := by
  intro factorialCondition_15 htail n F hF k hk
  exact factorialCondition_15 n F k hk (htail n F hF)

end Corollaries
