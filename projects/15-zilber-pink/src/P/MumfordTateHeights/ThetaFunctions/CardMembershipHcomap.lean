import P.MumfordTateHeights.SymplecticBlockEmbeddings.Frame
import P.MumfordTateHeights.SymplecticBlockEmbeddings.ToSubmoduleLieMem
import P.MumfordTateHeights.ThetaFunctions.LtOfLeOfNeSubAddCancel
import P.MumfordTateHeights.ThetaFunctions.MYTraceSmul
import P.MumfordTateHeights.ThetaFunctions.SubringMatrix
import P.MumfordTateHeights.ThetaFunctions.TraceTraceSingleMul
import P.MumfordTateHeights.ThetaFunctions.Count
import P.MumfordTateHeights.ThetaFunctions.StatementEqProofType
import P.MumfordTateHeights.ThetaFunctions.LinearCombinationTraceSingleMul
import P.MumfordTateHeights.ThetaFunctions.SubmoduleMatrix4
import P.MumfordTateHeights.ThetaFunctions.SubmoduleMatrix5
import P.MumfordTateHeights.ThetaFunctions.SubmoduleMatrix6
import P.MumfordTateHeights.ThetaFunctions.ProjectionOntoOfForallLeNorm
import P.MumfordTateHeights.ThetaFunctions.SubmoduleToSubmoduleMap
import P.MumfordTateHeights.ThetaFunctions.SmulZeroLeTrans
import P.MumfordTateHeights.ThetaFunctions.ColLeRfl
import P.MumfordTateHeights.ThetaFunctions.EuclideanSpaceWithLp
import P.MumfordTateHeights.ThetaFunctions.UnfoldENNReal
import P.MumfordTateHeights.ThetaFunctions.ColHspanMap
import P.MumfordTateHeights.ThetaFunctions.AnalyticAtAnalyticAt
import P.MumfordTateHeights.ThetaFunctions.FinBasisUniv
import P.MumfordTateHeights.ThetaFunctions.MvPolynomialSubgroupCondition
import P.MumfordTateHeights.ThetaFunctions.MvPolynomialSubgroupCondition2
import P.MumfordTateHeights.ThetaFunctions.SMembership
import P.MumfordTateHeights.ThetaFunctions.CoefficientNorm
import P.MumfordTateHeights.ThetaFunctions.AddGt
import P.MumfordTateHeights.ThetaFunctions.SubmoduleMatrix3
import P.MumfordTateHeights.ThetaFunctions.SubmoduleMatrix2
import P.MumfordTateHeights.ThetaFunctions.SubmoduleMatrix
import P.MumfordTateHeights.ThetaFunctions.TsumMulTsumOfSummableNormSumArrowEquivProdArrow
import P.MumfordTateHeights.ThetaFunctions.NormOfNatOfNatMem
import P.MumfordTateHeights.ThetaFunctions.IsAlgClosedIsLocalRing
import P.MumfordTateHeights.ThetaFunctions.ExpIdentity
import P.MumfordTateHeights.ThetaFunctions.BlockDiagonalApplyEnv
import P.MumfordTateHeights.ThetaFunctions.Shift
import P.MumfordTateHeights.ThetaFunctions.FractionRingAlgebraMap

set_option autoImplicit false
namespace SiegelModularVarieties.MumfordTateBounds

theorem cardMembership : SubmoduleMatrixFrameData where
  hA1 := ThetaFunctions.submoduleMatrix_30
  hA2 := ThetaFunctions.submoduleMatrix_24
  hA3 := ThetaFunctions.submoduleMatrix_140
  frameInProof_4 := ThetaFunctions.hwHf
  hMap_10 := ThetaFunctions.submoduleToSubmoduleMap
  hB1 := ThetaFunctions.smulZeroLeTrans
  hB2 := ThetaFunctions.colLeRfl
  frameInProof_3 := ThetaFunctions.euclideanSpaceWithLp_2
  frameInProof_8 := ThetaFunctions.unfoldENNReal
  hMap_12 := ThetaFunctions.colHspanMap
  hC0Impl := ThetaFunctions.analyticAtAnalyticAt
  hcomapImpl := ThetaFunctions.finBasisUniv
  submoduleMatrix_60 := ThetaFunctions.MvPolynomialSubgroupCondition_7
  hMap_19 := ThetaFunctions.MvPolynomialSubgroupCondition_11
  frameInProof_28 := ThetaFunctions.sMembership_15
  submoduleMatrix_8 := ThetaFunctions.coefficientNormInProof_10
  hC3 := ThetaFunctions.addGt_8
  submoduleMatrix_21 := ThetaFunctions.submoduleMatrix_56
  submoduleMatrix_28 := ThetaFunctions.submoduleMatrix_111
  submoduleMatrix_142 := ThetaFunctions.submoduleMatrix_113
  hD0 _ := ThetaFunctions.finrankStrictBound
  frameInProof_9 := ThetaFunctions.D.mulIdentityCardGtLe
  frameInProof_25 := ThetaFunctions.valuationIdentity_8
  hR1 := ThetaFunctions.residueIffSub
  hZ1 := ThetaFunctions.Z.z1Impl
  hZ2 := ThetaFunctions.Z.z2Impl
  hK0 _ := ThetaFunctions.mvPolynomialInProof
  frameInProof_75 := ThetaFunctions.toSubmoduleLieMem
  hE1 := ThetaFunctions.expIdentity_5
  hE2Impl _ _ := ThetaFunctions.e2
  hMap_3 := ThetaFunctions.e3Impl
  hMap_7 := ThetaFunctions.e4
  fullCondition := ThetaFunctions.e5
  hF0 := ThetaFunctions.pairIdentity
  hF1Impl := ThetaFunctions.pairEqBase
  hMap_2 := ThetaFunctions.pairEqInt
  hD1 := inrLeCard
  coefficientNormInProof_12 := jSquaredOneApply
  hD2Impl := hasDerivAtGtEval
  hG1Impl := cartanMatrixIdentity
  hG2Impl := univIdentity_2
  hG3 := continuousLinearMapInProof
  subgroupInProof_13 := subgroupInProof_2
  mvPolynomialInProof_45 := decayLog
  hMap_14 := liftExistsNatGe
  frameInProof_17 := finrankPosTransLe
  coefficientNormInProof_5 := T.impLieMem
  hMap_15 := T.subDep_3
  coefficientNormInProof := T.linearIndependentIff
  hK1 := T.k1Impl
  hT2Impl := T.spanIff
  coefficientNormMvPolynomial_3 := T.hcCardGt
  coefficientNormInProof_18 := T.derivationMulIdentity
  coefficientNormMvPolynomial := T.t3Impl
  hcoordEach_2 := T.univPiFinset
  coefficientNormInProof_3 := T.ltOfLeOfNeSubAddCancel
  subgroupInProof_18 := T.powBoundInProof_10
  frameInProof_70 := baseRed_2
  frameInProof_71 := baseRed
  hCX := mulVecIdentity

theorem boundBound_2 (f : Frame) : ContainsSpecialLinearCondition ∧ ContainsSpecialLinearPderivCondition ∧ (AffineHeightInlIdentityCondition → ToRCondition) := algebraicIndependentAlgebraic cardMembership f

theorem cardMembershipHcomap_2 : ThetaFunctions.MatrixIntermediateFieldCondition_9 := cardMembership.submoduleMatrix_142 cardMembership.hA1 (cardMembership.submoduleMatrix_8 cardMembership.hA1 (cardMembership.hA3 cardMembership.hA2)
  (cardMembership.hMap_12 cardMembership.hB1 cardMembership.hB2 cardMembership.frameInProof_3 cardMembership.frameInProof_8) cardMembership.hcomapImpl (cardMembership.submoduleMatrix_60 cardMembership.hA1)
  (cardMembership.hMap_19 cardMembership.hC0Impl (cardMembership.submoduleMatrix_60 cardMembership.hA1)) cardMembership.frameInProof_28) cardMembership.hC3
  (cardMembership.submoduleMatrix_21 cardMembership.hA1 (cardMembership.hMap_10 cardMembership.frameInProof_4)) (cardMembership.submoduleMatrix_28 cardMembership.hA1)

end SiegelModularVarieties.MumfordTateBounds
