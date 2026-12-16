import P.PadicFrobeniusMethod.LocalFrobeniusData.MatrixCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ExponentiationThreshold
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
namespace PureShimura.PadicEtaleCharts
def MvPolynomialTopCondition_180 : Prop := PadicFrobenius.SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e _ => matrixInProof_3.LieFinrankCondition e.𝒜
end PureShimura.PadicEtaleCharts
