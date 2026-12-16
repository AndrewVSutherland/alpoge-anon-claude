module
public import P.ThetaNullHeights.PDerivationLifts.EvalRed
public import P.ThetaNullHeights.GradedReductionModels.WittVectorAddCoeff
public import P.ThetaNullHeights.GradedReductionModels.KeyPolynomial
public import P.ThetaNullHeights.GradedReductionModels.BaseWittVector
public import P.ThetaNullHeights.GradedReductionModels.HformSupport
public import P.ThetaNullHeights.GradedReductionModels.RedFrame
public import P.ThetaNullHeights.GradedReductionModels.RootMax

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

theorem hformSupport : ConePrimeCondition_10 :=
  redFrame_2 wittVectorAddCoeff (baseWittVector wittVectorAddCoeff)
    (hformSupport_2 keyPolynomial_2) evalRed_2

theorem coneCondition_9 : ConeCondition_16 :=
  rootMax hformSupport

end Arithmetic.AbelianHeights.PDerivationLifts
