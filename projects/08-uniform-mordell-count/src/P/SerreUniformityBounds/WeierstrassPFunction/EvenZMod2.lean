module
public import P.SerreUniformityBounds.WeierstrassPFunction.EvenZMod
public import P.SerreUniformityBounds.WeierstrassPFunction.Corollaries
public import P.SerreUniformityBounds.WeierstrassPFunction.OutPrime
public import P.SerreUniformityBounds.WeierstrassPFunction.AddSubgroupPeriodPair

@[expose] public section

namespace Corollaries

theorem evenZMod_3 : CorollariesCondition_173 :=
  corollariesInProof_253 evenZMod_2 outPrime_17
    addSubgroupPeriodPair periodPairBaseChange

end Corollaries
