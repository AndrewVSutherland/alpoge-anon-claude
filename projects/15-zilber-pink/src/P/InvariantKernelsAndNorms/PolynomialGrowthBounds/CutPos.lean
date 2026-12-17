import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CutPair
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.NatDegreeNeEval
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe5
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpSynthInstance
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MulLeftRightNsmulMemTheory
open Matrix Finset PureShimura.L
open W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2 IsStarProjectionCondition subgroupInProof_4 Pair DenMatrixCondition PrimeMatrixCondition matrixInProof_7)
open InvariantKernel (isAlgebraicIff submonoidInProof_4 CardSubMembershipCondition MatrixRankEvalDistinctSpanData matrixInProof_8 matrixZModIdentity CommuteIsHomogeneousCondition submonoidInProof_5)
open InvariantKernel.A FixedLocusForms FixedLocusForms.Bc
open FixedLocusForms.TraceFormEmbeddings hiding M
set_option maxHeartbeats 1000000 in
theorem cutPos (pos : MatrixPosDefCondition_3) (ld : SubsemiringDepMatrixCondition_6) : CutOutInWeightMatrixCondition_2 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d σ₀ cut σ₁ eeImpl hc U n => .up (.langSilvermanConjectureArithmetic (j := 23) (cutPair pos (SubsemiringDepMatrixCondition_6.toLexIdentity ld) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d σ₀ cut σ₁ eeImpl hc U n)
  fun R b ⟨⟨⟨⟨s1, _⟩, _⟩, s4Impl, cardGt, _, valuationSubringMembership, _⟩, _, p1, _, p2, ⟨u1, _, l, Ψ, primrecGtUnpair, wittVector⟩, isUnitEqMul⟩ => matrixLogMulBound PureShimuraBounds.B.TopHidingTheory.Q.natDegreeNeEval pos (SubsemiringDepMatrixCondition_6.toLexIdentity ld) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n R b isUnitEqMul s4Impl
    (PureShimuraBounds.SizeBounds.NcardLeNcardElimNoneTheory.idealInProof s1).1 (fun k => PureShimuraBounds.SizeBounds.subringIffSubalgebra.1 (cardGt k)) (PureShimuraBounds.SizeBounds.subringIffSubalgebra.1 valuationSubringMembership) (PureShimuraBounds.SizeBounds.subringIffSubalgebra.1 p1) (PureShimuraBounds.SizeBounds.subringIffSubalgebra.1 p2) d σ₀ cut σ₁ eeImpl hc
    ⟨U, PureShimuraBounds.SizeBounds.subringIffSubalgebra.1 u1, Ψ, fun i j => PureShimuraBounds.SizeBounds.NcardLeNcardElimNoneTheory.matrixInProof_46 (primrecGtUnpair i j) l, wittVector⟩)
end PureShimura.MulLeftRightNsmulMemTheory
