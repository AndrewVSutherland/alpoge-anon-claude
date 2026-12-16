module
public import P.FaltingsHeightBounds.NeronModels.Neron2
public import P.FaltingsHeightBounds.NeronModels.HstabRMembership
public import P.FaltingsHeightBounds.NeronModels.MvPowerSeriesCoeffMul
public import P.FaltingsHeightBounds.NeronModels.MvPolynomialAeval

@[expose] public section

namespace Arithmetic.AbelianHeights.Neron

public theorem neron_2 : LogConditionCondition :=
  LogConditionCondition.neron LogConditionCondition.hstabRMembership LogConditionCondition.mvPowerSeriesCoeffMul LogConditionCondition.mvPolynomialAeval_42

end Arithmetic.AbelianHeights.Neron
