import P.InvariantKernelsAndNorms.InvariantDistanceBounds.MatrixCondition
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.SubalgebraSubmoduleCondition
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe3
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe5
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms
open Matrix Complex
open W hiding MvPolynomialSubringCondition_3 PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)
open InvariantKernel hiding SubsemiringDepCoprimeCondition LocMeasureCondition_3 AddSubgroupFamCondition AddSubgroupLinearIndependent HImageDisjointAckConditionCondition SubsemiringDepMatrixCondition_2
theorem impLeRefl (mulIdentityAckMonoRight : PureShimuraBounds.W.ExistsNormLeMemClosedBallIffNormTheory.SubalgebraSubmoduleCondition_2) (hTR : FlipClosedCondition) (hMulDistinct_2 : ModelClosedConditionCondition) (hFI : SubmoduleMatrixAlgebraicCondition_2) (transcendentalZMod : PolynomialEvalCondition) (hBC : MvPolynomialTopCondition_25) (hHK : MvPolynomialTopCondition_92) : MvPolynomialTopCondition_117 := fun D₀ y₀ t₀ c n => .up (.langSilvermanConjectureArithmetic (j := 892)
  ((hbcInProof hTR hMulDistinct_2 hFI transcendentalZMod hBC hHK D₀ y₀ t₀ c n).imp fun _ ⟨τ, h⟩ => .intro τ (b := ⟨fun _ _ => trivial⟩) h) fun R _ s =>
  ⟨PureShimuraBounds.A 892 R, le_refl (PureShimuraBounds.A 892 R), .intro () (b := ⟨fun _ _ => trivial⟩) ⟨trivial, fun D ι X t a l b e B Z k f mvPolynomialInProof hf i =>
    PureShimuraBounds.W.ExistsNormLeMemClosedBallIffNormTheory.mulIdentityPolynomialIdentity mulIdentityAckMonoRight (PureShimuraBounds.SizeBounds.submoduleIff_6.1 s.1.1.1) s.2.1 hBC hHK c (PureShimuraBounds.SizeBounds.isAlgebraicInProof_13.1 s.1.2.1) (fun i => PureShimuraBounds.SizeBounds.subringIffSubalgebra.1 (s.1.2.2 i))
      D ι X t a l b e i B Z k f mvPolynomialInProof hf⟩⟩)
end PureShimura.FixedLocusForms
