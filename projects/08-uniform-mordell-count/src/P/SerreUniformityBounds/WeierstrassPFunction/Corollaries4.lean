module
public import P.SerreUniformityBounds.WeierstrassPFunction.DerivEqZero

@[expose] public section

namespace Corollaries

theorem corollariesInProof_181 : AnalyticAtDerivCondition_3 :=
  fun _ _ _ _ _ _ _ isSymmInProof_32 hdetImpl hj hψ hrel hnc ↦ derivEqZero isSymmInProof_32 hdetImpl hj hψ hrel hnc

end Corollaries
