import P.InvariantKernelsAndNorms.InvariantDistanceBounds.SpectrumCMul
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.SpectrumSmulOneEqDiagonal
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.MapPolynomialAevalOfNonemptyTheory
open Matrix Polynomial Finset
section
variable {R : Type} [CommRing R] (n : ℕ)
end
theorem relativeInequalityAt_23 : MatrixSubringCondition_24 := fun m => by
  obtain ⟨c, l, r, l', h⟩ := PureShimuraBounds.W.powEqNatDegree m
  have := PureShimuraBounds.SizeBounds.RelativeInequalityAt.differentiableOnGtEval l
  have := PureShimuraBounds.SizeBounds.RelativeInequalityAt.differentiableOnGtEval l'
  exact ⟨c, r, h⟩
end PureShimura.InvariantKernel.MapPolynomialAevalOfNonemptyTheory
