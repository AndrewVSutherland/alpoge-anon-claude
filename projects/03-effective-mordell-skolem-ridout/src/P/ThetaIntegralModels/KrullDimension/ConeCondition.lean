module
public import P.ThetaNullHeights.GradedReductionModels.ConeDivisibility
public import P.ThetaIntegralModels.KrullDimension.ActFactorHboundUnfold
public import P.ThetaIntegralModels.KrullDimension.MaxRange
public import P.ThetaIntegralModels.KrullDimension.ArithmeticAbelianHeights3
public import P.ThetaIntegralModels.JacobianMinorPatches.ExistsRatFuncFractionRing
public import P.ThetaIntegralModels.KrullDimension.ArithmeticAbelianHeights
public import P.ThetaIntegralModels.UniformCechExactness.KeyCardHspanDiff
public import P.ThetaNullHeights.GradedReductionModels.ConeCondition2
public import P.ThetaIntegralModels.KrullDimension.Hcone

@[expose] public section

namespace Arithmetic.AbelianHeights

theorem maxRangeSubmoduleQuotient : ConeCondition_9 :=
  maxRange_5 SubringCarrier.submoduleQuotient_2 SubringCarrier.arithmeticAbelianHeights_63 SubringCarrier.arithmeticAbelianHeights_85
    SubringCarrier.hflatIdeal oneDivPosCastPos aIdentity_90

theorem aIdentity_102 : ArithmeticAbelianHeightsCondition_30 := arithmeticAbelianHeights_32 aIdentity_90

theorem coneCondition_14 : ConeCondition_3 :=
  hconeInProof_2 Cone.RootMvPolynomialCondition
    (coneDivisibility maxRangeSubmoduleQuotient aIdentity_90 MinorPatches.arithmeticAbelianHeights_126 UniformCechExactness.keyCardHspanDiff)
    PDerivationLifts.coneCondition_9

end Arithmetic.AbelianHeights
