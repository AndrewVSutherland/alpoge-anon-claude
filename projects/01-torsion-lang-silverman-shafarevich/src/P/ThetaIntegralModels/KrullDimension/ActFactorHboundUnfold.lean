module
public import P.ThetaIntegralModels.KrullDimension.MvPolynomial
public import P.ThetaIntegralModels.SiegelModularForms.HboundUnfold
public import P.ThetaIntegralModels.KrullDimension.OneDivPosCastPos
public import P.ThetaIntegralModels.SiegelModularForms.AIdentity

@[expose] public section

namespace Arithmetic.AbelianHeights

theorem aIdentity_90 : ArithmeticAbelianHeightsCondition_20 := aIdentity_113 oneDivPosCastPos

theorem actFactorHboundUnfold : ArithmeticAbelianHeightsCondition_67 :=
  hTdefUnfold (actFactor oneDivPosCastPos)
    (hboundUnfold_2 aIdentity_90)

end Arithmetic.AbelianHeights
