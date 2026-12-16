module
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.CorollariesCondition2

public section

namespace Corollaries

theorem htailInProof_2 : CorollariesCondition_150 := by
  intro factorialCondition_15 hrootsInProof_10 htail f hf k hk
  exact (hrootsInProof_10 f).2 k (by omega) (factorialCondition_15 1 _ k hk ((hrootsInProof_10 f).1 (htail f hf)))

end Corollaries
