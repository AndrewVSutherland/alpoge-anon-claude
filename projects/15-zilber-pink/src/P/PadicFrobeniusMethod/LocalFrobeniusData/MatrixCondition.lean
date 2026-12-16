import P.PadicFrobeniusMethod.LocalFrobeniusData.SubmoduleSystem
import P.PadicFrobeniusMethod.LocalFrobeniusData.LieFinrankCondition

set_option autoImplicit false
namespace PureShimura.PadicEtaleCharts
def MatrixCondition_50 : Prop := PadicFrobenius.SubgroupTopCondition_2 fun e _ => matrixInProof_3.LieFinrankCondition e.𝒜
end PureShimura.PadicEtaleCharts
