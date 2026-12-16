import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.Matrix
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.FromBlocksApplyRank
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ForallImpCoe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
namespace PureShimura.InvariantKernel
open Matrix
section heeInProof_2
variable {m : ℕ}
end heeInProof_2
theorem addGt_85 : MatrixSubringCondition_14 := fun m => ⟨2 * m + 3, PureShimuraBounds.IsUnitDetJNotOddIffEvenTheory.addGt_96 m⟩
end PureShimura.InvariantKernel
