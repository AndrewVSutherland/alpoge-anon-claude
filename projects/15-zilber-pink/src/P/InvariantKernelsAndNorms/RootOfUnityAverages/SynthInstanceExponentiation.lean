import P.InvariantKernelsAndNorms.RootOfUnityAverages.Subalgebra
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.RootOfUnityAverages.MatrixMvPolynomial
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ForallImpCoe2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.CentralizerPairTheory
open Matrix NormedSpace TraceFormEmbeddings PureShimura.L PureShimura.GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory Module
open W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2 IsStarProjectionCondition subgroupInProof_4 Pair PrimeMatrixCondition matrixInProof_7)
open InvariantKernel (instValuationSubringMax CardSubMembershipCondition)
open InvariantKernel.A
open sourceInProof (kroneckerMapEqTrace iffAndCongrLeftMulVecMulVec rankIdentity_2 isHomogeneousMemAlgebraMap mapDomainEqDegree normedSpaceMemS aevalMemS)
section
variable {m m₀ : ℕ} {𝔅 : Subalgebra ℚ (FlipCondition m₀ ℚ)} (κ : 𝔅 →ₐ[ℚ] FlipCondition m ℚ) (a P : FlipCondition m ℝ) {x : FlipCondition m₀ ℝ} {y : FlipCondition m ℝ}
variable {κ a P}
end
variable {D : Dt} {m : ℕ} {ρ : Fin D.n → FlipCondition m ℚ} {ψ a : FlipCondition m ℚ} {z : FlipCondition m ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {e : Fin 2 → FlipCondition m ℚ} {y : MatrixMvPolynomialCondition D.n ℝ}
theorem posInProof_4 (pos : MatrixPosDefCondition_3) : MatrixMvPolynomialCondition_17 := matrixMvPolynomial_27 pos
end PureShimura.FixedLocusForms.CentralizerPairTheory
