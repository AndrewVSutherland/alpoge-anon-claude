import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.UniformPoints2
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.FromBlocksApplyRank
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ForallImpCoe
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ForallImpCoe2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms
open Matrix CommuteTraceTheory
theorem uniformPoints_95 (subIsSymm : InvariantKernel.MatrixSubringCondition_14) : MatrixSubringCondition_23 := fun m => .up (.langSilvermanConjectureArithmetic ⟨_, PureShimuraBounds.IsUnitDetJNotOddIffEvenTheory.mulGt_46 m⟩ fun R b s => PureShimuraBounds.IsUnitDetJNotOddIffEvenTheory.uniformPoints_10 m R b s)
end PureShimura.FixedLocusForms
