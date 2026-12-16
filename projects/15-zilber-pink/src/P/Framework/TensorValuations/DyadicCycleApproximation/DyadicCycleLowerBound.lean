module
public import P.Framework.TensorValuations.DyadicCycleApproximation.DualNumber
public import P.Framework.TensorValuations.DyadicCycleApproximation.HspanCond2

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound

theorem dyadicCycleLowerBound : DyadicCycleLowerBound := by
  by_contra h
  exact dualNumber_3 (ForAllDataTranscendentalCondition.permCondition h) (ForAllDataTranscendentalCondition.hspanCond_2 h)

end ArithmeticProofFramework.DyadicCycleBound
