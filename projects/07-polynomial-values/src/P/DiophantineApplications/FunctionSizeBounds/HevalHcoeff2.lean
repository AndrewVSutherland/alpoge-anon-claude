module
public import P.DiophantineApplications.FunctionSizeBounds.HEvalCharZero
public import P.DiophantineApplications.CurveDerivativeSizes.EmptyHT
public import P.DiophantineApplications.FunctionSizeBounds.HevalHcoeff
public import P.DiophantineApplications.CurveDerivativeSizes.EqZeroOrPosCard
public import P.DiophantineApplications.FunctionSizeBounds.HconstToFun
public import P.DiophantineApplications.FunctionSizeBounds.LeSelfPow
public import P.DiophantineApplications.CurveDerivativeSizes.AlgInjectiveIdentity

@[expose] public section

namespace Corollaries.Curves

theorem hevalHcoeff_2 : LiftMatrixCondition :=
  hEvalCharZero emptyHT hevalHcoeff
    eqZeroOrPosCard hconstToFun leSelfPow_4
    algInjectiveIdentity

end Corollaries.Curves
