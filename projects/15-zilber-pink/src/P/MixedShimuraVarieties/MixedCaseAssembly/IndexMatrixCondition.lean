import P.MixedShimuraVarieties.MixedCaseAssembly.MidExt
import P.SiegelModularVarieties.SiegelSpaceAction.FinValuationAtlas
import P.MixedShimuraVarieties.MixedSiegelBounds.RecThreePos
import P.MixedShimuraVarieties.MixedCaseAssembly.FlowTan
import P.MixedShimuraVarieties.MixedShimuraBounds.TransitionMap
import P.MixedShimuraVarieties.MixedShimuraData.TransitionMap
import P.MixedShimuraVarieties.LieAlgebraLifts.Ambient
import P.MixedShimuraVarieties.MixedCaseAssembly.FderivGtRel
import P.MixedShimuraVarieties.MixedCaseAssembly.TwoFamGenSymData
import P.MixedShimuraVarieties.CutOutByForms.Noeth
import P.MixedShimuraVarieties.MixedShimuraData.AlgebraicIndependentGt
import P.MixedShimuraVarieties.MixedCaseAssembly.MonoDepGt
import P.MixedShimuraVarieties.MixedCaseAssembly.MatrixRadicalDecreasingBy
import P.MixedShimuraVarieties.MixedCaseAssembly.IdealEqLog
import P.MixedShimuraVarieties.MixedCaseAssembly.MonoDepGt2
import P.MixedShimuraVarieties.MixedCaseAssembly.InfinitePlace
import P.MixedShimuraVarieties.MixedLieSubalgebras.RedL
import P.MixedShimuraVarieties.LieAlgebraLifts.Nonnegative
import P.MixedShimuraVarieties.LieAlgebraLifts.MonoImageSubsetIff
import P.MixedShimuraVarieties.LieAlgebraLifts.ValuationSubmonoidCondition
import P.MixedShimuraVarieties.DatumProducts.MapDomainModel
import P.MixedShimuraVarieties.DatumProducts.EvalRenameOver
import P.MixedShimuraVarieties.MixedCaseAssembly.IndBij
import P.MixedShimuraVarieties.DatumProducts.InfinitePlace7
import P.MixedShimuraVarieties.LieAlgebraLifts.SubDepAddBound
import P.MixedShimuraVarieties.MixedCaseAssembly.MonoDepGt4
import P.MixedShimuraVarieties.MixedCaseAssembly.Matrix
import P.MixedShimuraVarieties.DatumProducts.PaTgt
import P.MixedShimuraVarieties.DatumProducts.InfinitePlace3
import P.MixedShimuraVarieties.LieAlgebraLifts.ExistsFilterChart
import P.MixedShimuraVarieties.DatumProducts.CompOfEqSumDotProduct
import P.SiegelThetaBounds.MonodromyBounds.AddPosCard
import P.SiegelThetaBounds.MonodromyBounds.MatrixRadicalDecreasingBy
import P.SiegelThetaBounds.MonodromyBounds.FderivLeNonnegative
import P.SiegelThetaBounds.MonodromyBounds.IntCard
import P.MixedShimuraVarieties.MixedShimuraBounds.AddBound
import P.SiegelThetaBounds.MonodromyBounds.IsNoetherianRingIsAlgebraicCondition
import P.SiegelThetaBounds.ThetaMapImages.ValuationSubring
import P.SiegelModularVarieties.AnalyticZeroLoci.Hyperfilter
import P.MixedShimuraVarieties.LieAlgebraLifts.LieDefCommute
import P.MixedShimuraVarieties.MixedShimuraData.ReLmImLm
import P.MixedShimuraVarieties.MixedShimuraData.CenterInvariant2
import P.MixedShimuraVarieties.MixedShimuraData.CenterInvariant
import P.MixedShimuraVarieties.MixedShimuraData.CenterInvariant3
import P.MixedShimuraVarieties.JacobiForms.ToCMulVecLin
import P.SiegelModularVarieties.SiegelSpaceAction.SubringMap
import P.MixedShimuraVarieties.ThetaFormComparison.Den
import P.MixedShimuraVarieties.JacobiForms.SubringFderivGt
import P.MixedShimuraVarieties.ThetaFormComparison.SingleIdentityLeD
import P.MixedShimuraVarieties.CutOutByForms.SEqMvPolynomial
import P.MixedShimuraVarieties.DatumProducts.MonoDepGt
import P.MixedShimuraVarieties.JacobiForms.CastAddToC
import P.MixedShimuraVarieties.LieAlgebraLifts.MonoDepGt

set_option autoImplicit false
set_option linter.unusedVariables false
namespace MixedShimura.RelationTransGenCondition
open PureShimura
structure IndexMatrixCondition_2 : Prop where
theorem mvPolynomialInProof_713 (n : IndexMatrixCondition_2) : SubmoduleMatrixBinaryPolynomial :=
  MixedShimura.mvPolynomialInProof_2.sEqMvPolynomial submoduleFrameSubalgebra
theorem coreCondition_8 (n : IndexMatrixCondition_2) : SubMembershipIsFormCondition :=
  MixedShimura.D.sumMemMap submoduleFrameSubalgebra
theorem coreCondition_9 (n : IndexMatrixCondition_2) : BaseVarSubMembershipCondition :=
  MixedShimura.D.traceMemSpan submoduleFrameSubalgebra lieCanonicalHeights spanIdentityUniformPoints (coreCondition_8 n)
theorem coreCondition_7 (n : IndexMatrixCondition_2) : LieMinpolyIdentityCondition :=
  MixedShimura.L.andCongrAddMem submoduleFrameSubalgebra lieCanonicalHeights (coreCondition_8 n)
theorem coreCondition_17 (n : IndexMatrixCondition_2) : ModelSubmoduleSubmoduleCondition :=
  MixedShimura.M.onePosModel submoduleFrameSubalgebra
theorem coreCondition_50 (n : IndexMatrixCondition_2) : coreCondition_5 :=
  MixedShimura.NumberFieldLogHeightCondition_2.isAlgebraicAdjoin_2 submoduleFrameSubalgebra lieCanonicalHeights (coreCondition_17 n)
theorem coreCondition_11 (n : IndexMatrixCondition_2) : MinpolyIdentityIsOpenCondition :=
  MixedShimura.ModelSequenceOfBlowupsCondition.subFinrankXMembership submoduleFrameSubalgebra lieCanonicalHeights (coreCondition_8 n)
theorem coreConditionPts (n : IndexMatrixCondition_2) : InfinitePlaceModelCondition :=
  MixedShimura.M.monoBaseVar submoduleFrameSubalgebra lieCanonicalHeights
theorem coreConditionPts_2 (n : IndexMatrixCondition_2) : IsCompactSubgroupCondition :=
  MixedShimura.ModelSequenceOfBlowupsCondition.monoImageSubsetIff submoduleFrameSubalgebra lieCanonicalHeights (coreCondition_9 n)
theorem pts_8 (n : IndexMatrixCondition_2) : InfinitePlaceSubgroupZModCondition :=
  MixedShimura.NumberFieldValuationCondition_2.powDvdEval submoduleFrameSubalgebra lieCanonicalHeights spanIdentityUniformPoints (MixedSiegelCaseAssembly.submoduleMatrixCoefficientNorm_2 ⟨⟩) (MixedSiegelCaseAssembly.allDataSubmoduleMatrix ⟨⟩) (MixedSiegelCaseAssembly.submoduleMatrixIdealCondition_3 ⟨⟩) (SymplecticEmbeddingZilberPink.ToCConjOfRealTheory.vEqZero MidExtTheory.pts MidExtTheory.gEqInl)
theorem coreConditionPts_4 (n : IndexMatrixCondition_2) : InfinitePlaceLieCondition :=
  OptimalSubvarieties.hMap_35.monoDepGt_4 submoduleFrameSubalgebra
theorem coreConditionPts_3 (n : IndexMatrixCondition_2) : InfinitePlaceSubfieldCondition_2 :=
  MixedShimura.NumberFieldLogHeightCondition_2.infinitePlaceInProof_10 submoduleFrameSubalgebra lieCanonicalHeights (coreCondition_8 n) (coreCondition_7 n) (coreCondition_11 n) (coreConditionPts n) (pts_8 n) (coreConditionPts_4 n)
theorem coreCondition_14 (n : IndexMatrixCondition_2) : MatrixOptCondition :=
  (coreCondition_50 n) (coreCondition_9 n) (coreCondition_7 n) (coreCondition_11 n) (coreConditionPts n) (coreConditionPts_2 n) (coreConditionPts_3 n)
theorem coreConditionNormBound (n : IndexMatrixCondition_2) : InfinitePlaceSubmoduleCondition :=
  MixedShimura.NumberFieldLogHeightCondition_2.infinitePlaceInProof_14 submoduleFrameSubalgebra lieCanonicalHeights (coreCondition_9 n) (coreCondition_7 n) (coreCondition_17 n) (coreCondition_14 n)
theorem normBoundCoreCondition_2 (n : IndexMatrixCondition_2) : MinpolyIdentityFinrankCondition :=
  MixedShimura.S.coefficientNormSpanIdentity submoduleFrameSubalgebra spanIdentityUniformPoints
theorem normBoundCoreCondition (n : IndexMatrixCondition_2) : IsAlgClosedDenCondition :=
  MixedShimura.EqTsubOfAddEqFromColsZeroTheory.normBoundInProof_55 submoduleFrameSubalgebra lieCanonicalHeights (coreCondition_7 n)
theorem subgroupEquivUniformBounds (n : IndexMatrixCondition_2) : SubfieldCountableCondition :=
  MixedShimura.S.subgroupEquiv_2 
theorem uniformBoundsMatrix (n : IndexMatrixCondition_2) : RangeAdjoinCondition :=
  MixedShimura.S.ToIsHausdorffIsRegularTheory.uniformBounds_19 
theorem matrixProjectiveVarieties (n : IndexMatrixCondition_2) : ClosedFormsCondition :=
  MixedShimura.SeparatingForms.centerInvariantCone (PureShimuraFromComplexityBound.subringInProof_46 ⟨⟩) (uniformBoundsMatrix n) (subgroupEquivUniformBounds n)
theorem projectiveVarietiesMulMembership (n : IndexMatrixCondition_2) : AddSubgroupMatrixCondition :=
  MixedShimura.ProjectiveVarietiesImpl.mulMembership submoduleFrameSubalgebra lieCanonicalHeights
theorem valFderivDen (n : IndexMatrixCondition_2) : AddSubgroupMatrixCondition_3 :=
  MixedShimura.ComapIdentityIsGaloisCondition.valFderiv (subgroupEquivUniformBounds n) submoduleFrameSubalgebra lieCanonicalHeights
theorem denCoreCondition (n : IndexMatrixCondition_2) : IsAlgClosedMvPolynomialCondition_2 :=
  MixedShimura.RankTransposeToCTheory.den submoduleFrameSubalgebra lieCanonicalHeights (subgroupEquivUniformBounds n)
theorem coreCondition_20 (n : IndexMatrixCondition_2) : CharZeroIntermediateFieldCondition_7 :=
  MixedShimura.RankTransposeToCTheory.isAlgebraicFieldDual submoduleFrameSubalgebra lieCanonicalHeights (subgroupEquivUniformBounds n)
theorem coreCondition_22 (n : IndexMatrixCondition_2) : ComapIdentityOfRealCondition :=
  MixedShimura.RankTransposeToCTheory.matrixIdentity_139 submoduleFrameSubalgebra (subgroupEquivUniformBounds n)
theorem coreConditionSubring (n : IndexMatrixCondition_2) : InfinitePlaceClosedCondition :=
  MixedShimura.ModelSequenceOfBlowupsCondition.subringMapInProof_2 submoduleFrameSubalgebra lieCanonicalHeights (coreCondition_8 n) (coreCondition_9 n) (coreConditionPts_2 n) (coreCondition_17 n) (coreConditionPts n) (coreCondition_14 n) (normBoundCoreCondition n) (subgroupEquivUniformBounds n) (matrixProjectiveVarieties n) (denCoreCondition n) (coreCondition_20 n) (coreCondition_22 n)
theorem subringCoreCondition (n : IndexMatrixCondition_2) : ClosedConditionFormsCondition :=
  MixedShimura.Sc.subringFderivGt submoduleFrameSubalgebra lieCanonicalHeights (ModelSequenceOfBlowupsCondition.subringInProof_19 submoduleFrameSubalgebra) (coreCondition_8 n) (coreCondition_9 n) (coreConditionPts_2 n) (coreConditionPts n) (coreCondition_14 n) (subgroupEquivUniformBounds n) (projectiveVarietiesMulMembership n) (denCoreCondition n) (coreCondition_20 n) (coreCondition_22 n) (matrixProjectiveVarieties n) (normBoundCoreCondition_2 n) (normBoundCoreCondition n)
theorem expIdentityCoreCondition_2 (n : IndexMatrixCondition_2) : SubgroupCanonicalHeightsCondition :=
  MixedShimura.MatrixSpanBoundCondition.infinitePlaceInProof_6 submoduleFrameSubalgebra lieCanonicalHeights
theorem expIdentityCoreCondition (n : IndexMatrixCondition_2) : MemPtsBaseVarCondition :=
  MixedShimura.D.expIdentity_23 submoduleFrameSubalgebra lieCanonicalHeights spanIdentityUniformPoints
theorem coreConditionTheore (n : IndexMatrixCondition_2) : IsOpenIsConnectedCondition_2 :=
  MixedShimura.ModelSequenceOfBlowupsCondition.gMembershipSubFinrank submoduleFrameSubalgebra lieCanonicalHeights (coreCondition_8 n)
theorem coreCondition_21 (n : IndexMatrixCondition_2) : SubmoduleSubmoduleCondition_4 :=
  MixedShimura.L.addBoundMax submoduleFrameSubalgebra lieCanonicalHeights
theorem coreCondition_41 (n : IndexMatrixCondition_2) : ValuationConditionClosureCondition :=
  MixedShimura.NumberFieldLogHeightCondition_2.subDepAddBound submoduleFrameSubalgebra lieCanonicalHeights (coreCondition_8 n)
theorem conjCoreCondition (n : IndexMatrixCondition_2) : AlgebraicNumbersCondition_3 :=
  MixedShimura.MatrixSpanBoundCondition.addBoundLieClosure submoduleFrameSubalgebra lieCanonicalHeights spanIdentityUniformPoints
theorem conjCoreCondition_5 (n : IndexMatrixCondition_2) : ∀ S, InfinitePlaceIsAlgebraicCondition S :=
  fun S => MixedShimura.MatrixSpanBoundCondition.monoBase submoduleFrameSubalgebra spanIdentityUniformPoints S
theorem conjCoreCondition_2 (n : IndexMatrixCondition_2) : ∀ S, IsAlgebraicSpecCondition S :=
  fun S => (expIdentityCoreCondition_2 n) spanIdentityUniformPoints.conj (coreCondition_9 n) (expIdentityCoreCondition n) (coreCondition_7 n) (coreCondition_11 n) (coreConditionTheore n) (coreCondition_21 n) (coreCondition_17 n) (coreConditionPts n) (coreCondition_14 n) (coreCondition_41 n) (conjCoreCondition n) S ((conjCoreCondition_5 n) S)
theorem mvPolynomialBase_5 (n : IndexMatrixCondition_2) : BallConditionCondition :=
  (mvPolynomialInProof_713 n) lieCanonicalHeights.base (coreCondition_9 n) (coreCondition_7 n) (coreConditionNormBound n) (normBoundCoreCondition_2 n) (normBoundCoreCondition n) (subgroupEquivUniformBounds n) (matrixProjectiveVarieties n) (projectiveVarietiesMulMembership n) (valFderivDen n) (coreConditionSubring n) (subringCoreCondition n) (conjCoreCondition_2 n)
theorem clsConditionOverComap (n : IndexMatrixCondition_2) : ClsConditionCondition_2 :=
  MixedShimura.algebraicIndependentGt 
theorem clsConditionOverComap_2 (n : IndexMatrixCondition_2) : SubringPullCondition :=
  MixedShimura.sMemEval submoduleFrameSubalgebra.G submoduleFrameSubalgebra.k
theorem clsCondition_3 (n : IndexMatrixCondition_2) : ClsCondition :=
  MixedShimura.overComap submoduleFrameSubalgebra.G submoduleFrameSubalgebra.k
theorem coreConditionStarIdentity_3 (n : IndexMatrixCondition_2) : ClsConditionCondition :=
  MixedShimura.monoDepGt_6 submoduleFrameSubalgebra (PureShimuraFromComplexityBound.canonicalHeights_7 ⟨⟩)
theorem coreConditionStarIdentity (n : IndexMatrixCondition_2) : SubgroupZModSubmoduleCondition :=
  MixedShimura.L.dsimpAddZero submoduleFrameSubalgebra lieCanonicalHeights (coreCondition_8 n)
theorem coreConditionStarIdentity_2 (n : IndexMatrixCondition_2) : UniqCondition :=
  MixedShimura.matrixRadicalDecreasingBy submoduleFrameSubalgebra lieCanonicalHeights (coreCondition_8 n) (coreCondition_11 n) (coreCondition_17 n)
theorem starIdentityCoreCondition (n : IndexMatrixCondition_2) : MeasurableSpaceMeasureCondition :=
  MixedShimura.T.starIdentity submoduleFrameSubalgebra lieCanonicalHeights spanIdentityUniformPoints (coreCondition_7 n)
theorem coreConditionAtlas_2 (n : IndexMatrixCondition_2) : InfinitePlaceSubfieldCondition :=
  MixedShimura.T.monoDepGt_5 submoduleFrameSubalgebra lieCanonicalHeights spanIdentityUniformPoints (coreCondition_7 n) (coreConditionPts n) (coreCondition_14 n) (coreCondition_41 n) (starIdentityCoreCondition n)
theorem coreConditionAtlas (n : IndexMatrixCondition_2) : SubgroupZModMinpolyIdentityCondition :=
  MixedShimura.L.submoduleSubgroupZMod submoduleFrameSubalgebra (coreCondition_8 n)
theorem atlasCoreCondition (n : IndexMatrixCondition_2) : BaseMetricCondition :=
  MixedShimura.A.finValuationAtlas_2 submoduleFrameSubalgebra lieCanonicalHeights o.atlas o.en (coreCondition_7 n) (coreConditionTheore n) (coreConditionAtlas n)
theorem finValuationCoreCondition (n : IndexMatrixCondition_2) : ClosedConditionSubmoduleCondition_2 :=
  MixedShimura.G.injectivePolynomialMid submoduleFrameSubalgebra lieCanonicalHeights spanIdentityUniformPoints (A.finValuation lieCanonicalHeights) (coreCondition_8 n) o.atlas o.autExpIdentity (coreCondition_9 n) (coreCondition_7 n) (coreCondition_11 n) (coreConditionTheore n) (coreConditionPts n) (coreCondition_14 n) (coreConditionNormBound n) (coreConditionAtlas_2 n) (atlasCoreCondition n)
theorem coreCondition_47 (n : IndexMatrixCondition_2) : ClosedConditionSubmoduleCondition_3 :=
  (coreConditionStarIdentity_2 n) (coreCondition_9 n) (coreCondition_7 n) (coreConditionTheore n) (coreConditionPts n) (coreCondition_14 n) (coreConditionNormBound n) (finValuationCoreCondition n)
theorem coreCondition_13 (n : IndexMatrixCondition_2) : StarRingEndNcardCondition :=
  MixedShimura.M.intermediateFieldIdentity 
theorem coreCondition_48 (n : IndexMatrixCondition_2) : InfinitePlaceSubgroupZModCondition_2 :=
  MixedShimura.monoDepGt submoduleFrameSubalgebra lieCanonicalHeights spanIdentityUniformPoints (coreCondition_8 n) (coreCondition_9 n) (coreCondition_7 n) (coreConditionStarIdentity n) (coreCondition_13 n) (coreCondition_17 n) (conjCoreCondition n) (coreConditionAtlas_2 n) (coreConditionNormBound n) (coreCondition_14 n)
theorem coreConditionConj (n : IndexMatrixCondition_2) : AevalIdentitySubmoduleCondition :=
  (coreConditionStarIdentity_3 n) (coreCondition_9 n) (coreCondition_7 n) (coreConditionStarIdentity n) (coreCondition_14 n) (coreConditionNormBound n) (coreCondition_47 n) (coreCondition_48 n)
theorem conjCoreCondition_3 (n : IndexMatrixCondition_2) : ClsConditionCondition_4 :=
  MixedShimura.sumLeCardNsmulNsmulEqMul submoduleFrameSubalgebra lieCanonicalHeights (PureShimuraFromComplexityBound.subgroupZMod_14 ⟨⟩) (PureShimuraFromComplexityBound.subgroupSubalgebra_7 ⟨⟩)
theorem conjCoreCondition_4 (n : IndexMatrixCondition_2) : AevalIdentitySubmoduleCondition_3 :=
  (conjCoreCondition_3 n) spanIdentityUniformPoints.conj (coreCondition_9 n) (expIdentityCoreCondition n) (coreCondition_7 n) (coreCondition_21 n) (coreConditionStarIdentity n) (coreCondition_14 n) (conjCoreCondition_5 n) (coreCondition_48 n)
theorem coreConditionClsCondition (n : IndexMatrixCondition_2) : ClsConditionCondition_3 :=
  MixedShimura.MatrixSpanBoundCondition.monoDepGt_3 submoduleFrameSubalgebra lieCanonicalHeights spanIdentityUniformPoints
theorem coreConditionClsCondition_2 (n : IndexMatrixCondition_2) : AevalIdentitySubmoduleCondition_2 :=
  (coreConditionClsCondition n) (coreCondition_7 n) (coreCondition_13 n) (coreConditionPts n) (coreCondition_14 n)
theorem clsCondition_6 (n : IndexMatrixCondition_2) : BallConditionCondition_2 :=
  (clsConditionOverComap n) (clsConditionOverComap_2 n) (clsCondition_3 n) (coreConditionConj n) (conjCoreCondition_4 n) (coreConditionClsCondition_2 n)
theorem coreConditionAmbient (n : IndexMatrixCondition_2) : MemPtsSubgroupZModCondition :=
  MixedShimura.D.ltMinMin submoduleFrameSubalgebra lieCanonicalHeights spanIdentityUniformPoints
theorem coreConditionAmbient_2 (n : IndexMatrixCondition_2) : SubgroupZModMemPtsCondition_2 :=
  MixedShimura.D.conjInProof_23 submoduleFrameSubalgebra spanIdentityUniformPoints
theorem coreConditionAmbient_3 (n : IndexMatrixCondition_2) : IntCardCondition :=
  MixedShimura.J.monoDepGt_2 submoduleFrameSubalgebra lieCanonicalHeights spanIdentityUniformPoints (coreCondition_11 n) (coreConditionAmbient n) (coreConditionAmbient_2 n)
theorem ambientCoreCondition (n : IndexMatrixCondition_2) : IsAlgClosedSubmoduleCondition :=
  MixedShimura.D.ambientImpl_2 spanIdentityUniformPoints
theorem coreCondition_51 (n : IndexMatrixCondition_2) : InfinitePlaceClosedCondition_3 :=
  MixedShimura.J.infinitePlaceInProof_11 submoduleFrameSubalgebra lieCanonicalHeights (coreCondition_9 n) (coreCondition_7 n) (coreCondition_11 n) (coreConditionTheore n) (coreCondition_17 n) (atlasCoreCondition n) (coreCondition_14 n)
theorem coreCondition_37 (n : IndexMatrixCondition_2) : BaseMvPolynomialCondition :=
  MixedShimura.N.existsFilterChart submoduleFrameSubalgebra lieCanonicalHeights (coreCondition_7 n) (coreCondition_11 n)
theorem coreConditionWithReducible (n : IndexMatrixCondition_2) : AevalIdentityIsAlgebraicCondition :=
  ((coreConditionAmbient_3 n) (ambientCoreCondition n) (coreCondition_9 n) (expIdentityCoreCondition n) (coreCondition_7 n) (coreConditionTheore n) (coreCondition_17 n) (coreConditionPts n) (coreCondition_14 n) (starIdentityCoreCondition n) (coreCondition_51 n) (coreCondition_37 n)).2
theorem withReducibleInProof_3 (n : IndexMatrixCondition_2) : InfinitePlaceMvPolynomialCondition :=
  MixedShimura.NumberFieldFinrankCondition_4.hbpImpl submoduleFrameSubalgebra (MixedSiegelCaseAssembly.mvPolynomialSubmoduleField ⟨⟩) (by first | with_reducible exact PureShimuraFromComplexityBound.idealConditionIdealCondition ⟨⟩ | with_reducible exact MixedSiegelCaseAssembly.intermediateFieldSubmoduleField ⟨⟩) (PureShimuraFromComplexityBound.submoduleFieldIntermediateField ⟨⟩) (MixedSiegelCaseAssembly.supportCard_3 ⟨⟩) (MixedSiegelCaseAssembly.supportCard_4 ⟨⟩) (MixedSiegelCaseAssembly.supportCardIdealCondition ⟨⟩) (by first | with_reducible exact PureShimuraFromComplexityBound.subgroupZMod_44 ⟨⟩ | with_reducible exact MixedSiegelCaseAssembly.idealConditionCoefficientNorm_11 ⟨⟩) (MixedSiegelCaseAssembly.finrankSpanIntermediateField_2 ⟨⟩) (MixedSiegelCaseAssembly.finrankSpanIntermediateField ⟨⟩)
theorem subMembershipCoreCondition (n : IndexMatrixCondition_2) : NumberFieldValuationSubringCondition_4 :=
  MixedShimura.NumberFieldFinrankCondition_4.subMembershipBound submoduleFrameSubalgebra lieCanonicalHeights o.subMembership o.adjoinIffSubmodule
theorem coreCondition_45 (n : IndexMatrixCondition_2) : InfinitePlaceClosedCondition_2 :=
  MixedShimura.monoDepGt_7 submoduleFrameSubalgebra lieCanonicalHeights (coreCondition_8 n) (coreCondition_9 n) (coreCondition_7 n) (coreConditionAtlas n) (coreConditionPts n) (coreCondition_17 n) (coreCondition_14 n)
theorem coreConditionHcomapRange (n : IndexMatrixCondition_2) : ClosedDimCondition_2 :=
  ((coreConditionAmbient_3 n) (ambientCoreCondition n) (coreCondition_9 n) (expIdentityCoreCondition n) (coreCondition_7 n) (coreConditionTheore n) (coreCondition_17 n) (coreConditionPts n) (coreCondition_14 n) (starIdentityCoreCondition n) (coreCondition_51 n) (coreCondition_37 n)).1
theorem hcomapRange_2 (n : IndexMatrixCondition_2) : R.PowerSeriesSubIffCondition :=
  MixedShimura.R.C.addPosCard 
theorem hcomapRange_3 (n : IndexMatrixCondition_2) : R.CanonicalHeightsPowerSeriesCondition :=
  MixedShimura.R.C.hcomapRange (PureShimuraFromComplexityBound.forAllDataStar_3 ⟨⟩) (PureShimuraFromComplexityBound.forAllDataStar_2 ⟨⟩) (PureShimuraFromComplexityBound.forAllDataStar ⟨⟩) (PureShimuraFromComplexityBound.relSubgroupRel ⟨⟩) (PureShimuraFromComplexityBound.idealConditionAll ⟨⟩) (PureShimuraFromComplexityBound.allSubgroupRel ⟨⟩) (PureShimuraFromComplexityBound.uniformPoints_39 ⟨⟩) (PureShimuraFromComplexityBound.subgroupSubalgebra_5 ⟨⟩) (PureShimuraFromComplexityBound.lieLieTheor ⟨⟩)
theorem withReducibleInProof_2 (n : IndexMatrixCondition_2) : SubgroupSubalgebraStabCondition_2 :=
  MixedShimura.DvdNatAbsTraceTransposeTheory.hpMvPolynomial (PureShimuraFromComplexityBound.subgroupZModModel ⟨⟩) (PureShimuraFromComplexityBound.subgroupZMod_21 ⟨⟩) (PureShimuraFromComplexityBound.subgroupZMod_25 ⟨⟩)
theorem withReducibleInProof (n : IndexMatrixCondition_2) : R.CanonicalHeightsCondition :=
  MixedShimura.R.intCard (PureShimuraFromComplexityBound.subringLieUniformBounds ⟨⟩) (PureShimuraFromComplexityBound.subgroupRelMvPolynomial ⟨⟩) (PureShimuraFromComplexityBound.subgroupSubalgebra_5 ⟨⟩) (by first | with_reducible exact PureShimuraFromComplexityBound.mvPolynomialInProof_136 ⟨⟩ | with_reducible exact PureShimuraFromComplexityBound.mvPolynomialInProof_253 ⟨⟩) (PureShimuraFromComplexityBound.spanBoundMvPolynomial ⟨⟩) (by first | with_reducible exact PureShimuraFromComplexityBound.submoduleMatrixSupportCard ⟨⟩ | with_reducible exact PureShimuraFromComplexityBound.mvPolynomialHcoordEach ⟨⟩) (PureShimuraFromComplexityBound.mvPolynomialHcoordEach_2 ⟨⟩) (PureShimuraFromComplexityBound.hcoordEach_5 ⟨⟩) (PureShimuraFromComplexityBound.coefficientNormAllData ⟨⟩) (PureShimuraFromComplexityBound.coefficientNormInProof_8 ⟨⟩) (PureShimuraFromComplexityBound.ncardCardIdealCondition ⟨⟩) (PureShimuraFromComplexityBound.idealConditionCoefficientNorm ⟨⟩) (PureShimuraFromComplexityBound.equivPerm_12 ⟨⟩)
theorem withReducibleInProof_4 (n : IndexMatrixCondition_2) : R.UniqCondition :=
  MixedShimura.R.matrixRadicalDecreasingBy (PureShimuraFromComplexityBound.canonicalHeights_7 ⟨⟩) (PureShimuraFromComplexityBound.lieLieTheor_2 ⟨⟩) (PureShimuraFromComplexityBound.lieCanonicalHeights_2 ⟨⟩) (PureShimuraFromComplexityBound.subgroupSubalgebraCanonicalHeights ⟨⟩) (PureShimuraFromComplexityBound.equivPerm_12 ⟨⟩) (PureShimuraFromComplexityBound.equivPermSubgroupSubalgebra_2 ⟨⟩) (PureShimuraFromComplexityBound.subgroupSubalgebraSubmodule ⟨⟩) (PureShimuraFromComplexityBound.subgroupSubalgebraSubmodule_3 ⟨⟩) (PureShimuraFromComplexityBound.subgroupSubalgebra_10 ⟨⟩) (PureShimuraFromComplexityBound.subgroupSubalgebraSubmodule_2 ⟨⟩) (by first | with_reducible exact PureShimuraFromComplexityBound.subgroupSubalgebra_13 ⟨⟩ | with_reducible exact MixedSiegelCaseAssembly.coefficientNormInProof_26 ⟨⟩) (PureShimuraFromComplexityBound.subgroupSubalgebra_15 ⟨⟩) (by first | with_reducible exact PureShimuraFromComplexityBound.subgroupSubalgebra_17 ⟨⟩ | with_reducible exact MixedSiegelCaseAssembly.idealConditionCoefficientNorm_2 ⟨⟩) (PureShimuraFromComplexityBound.subgroupSubalgebra_6 ⟨⟩) (PureShimuraFromComplexityBound.subgroupSubalgebra_12 ⟨⟩) (by first | with_reducible exact PureShimuraFromComplexityBound.subgroupSubalgebra_16 ⟨⟩ | with_reducible exact MixedSiegelCaseAssembly.aIdentity_93 ⟨⟩) (by first | with_reducible exact PureShimuraFromComplexityBound.lieTheor ⟨⟩ | with_reducible exact PureShimuraFromComplexityBound.subgroupSubalgebra_8 ⟨⟩ | with_reducible exact MixedSiegelCaseAssembly.idealConditionCoefficientNorm_6 ⟨⟩) (PureShimuraFromComplexityBound.subgroupSubalgebra_14 ⟨⟩)
theorem withReducibleCanonicalHeights_2 (n : IndexMatrixCondition_2) : SubgroupSubalgebraStabCondition :=
  MixedShimura.DvdNatAbsTraceTransposeTheory.adjugateSub (PureShimuraFromComplexityBound.lieLieTheor ⟨⟩)
theorem withReducibleCanonicalHeights (n : IndexMatrixCondition_2) : R.IdealMvPolynomialCondition_8 :=
  (withReducibleInProof_4 n) (withReducibleCanonicalHeights_2 n)
theorem canonicalHeights_58 (n : IndexMatrixCondition_2) : R.CanonicalHeightsImpl :=
  (withReducibleInProof n) (withReducibleCanonicalHeights n)
theorem hcomapRangeWithReducible (n : IndexMatrixCondition_2) : R.SubringNumberFieldCondition :=
  (hcomapRange_3 n) submoduleFrameSubalgebra.wt o.aevalIff_29 (withReducibleInProof_2 n) (canonicalHeights_58 n)
theorem uniformBoundsSpanBound (n : IndexMatrixCondition_2) : R.arithmeticActionSubring true :=
  MixedShimura.R.uniformBounds_9 (MixedSiegelCaseAssembly.hscalarSubmoduleField ⟨⟩) (PureShimuraFromComplexityBound.submoduleField_4 ⟨⟩) (PureShimuraFromComplexityBound.uniformPointsSubgroupSubalgebra ⟨⟩) (PureShimuraFromComplexityBound.spanBound_17 ⟨⟩) (PureShimuraFromComplexityBound.valuationIdentityAll ⟨⟩)
theorem spanBound_27 (n : IndexMatrixCondition_2) : R.SubmoduleConditionTorsionPoints :=
  MixedShimura.R.spanBound_4 (PureShimuraFromComplexityBound.subringSpanBound_2 ⟨⟩) (PureShimuraFromComplexityBound.subIffSubgroup_2 ⟨⟩) (PureShimuraFromComplexityBound.allData_4 ⟨⟩)
theorem spanBoundHcomapRange_2 (n : IndexMatrixCondition_2) : R.FrameConditionCondition :=
  MixedShimura.R.fderivLeNonnegative (PureShimuraFromComplexityBound.uniformPointsSubgroupSubalgebra ⟨⟩) (PureShimuraFromComplexityBound.subringSpanBound ⟨⟩) (PureShimuraFromComplexityBound.spanBound_17 ⟨⟩) (PureShimuraFromComplexityBound.spanBoundUniformPoints ⟨⟩) (PureShimuraFromComplexityBound.spanBoundUniformPoints_2 ⟨⟩) (PureShimuraFromComplexityBound.spanBoundUniformPoints_3 ⟨⟩)
theorem spanBoundHcomapRange (n : IndexMatrixCondition_2) : R.arithmeticActionSubring false :=
  (spanBound_27 n) submoduleFrameSubalgebra.wt submoduleFrameSubalgebra.h0 (spanBoundHcomapRange_2 n)
theorem hcomapRangeAevalIffMap (n : IndexMatrixCondition_2) : ∀ S, ContainsSpecialLinearCondition S → NumberFieldSubalgebraCondition_4 S :=
  fun S e => (hcomapRange_2 n) submoduleFrameSubalgebra.wt (hcomapRangeWithReducible n) (uniformBoundsSpanBound n) (spanBoundHcomapRange n) S (o.aevalIff_3 S) (o.contDiffAtGtFderiv S) e
theorem plusSubMembership_4 (n : IndexMatrixCondition_2) : ExpSymCondition_2 :=
  MixedShimura.R.toRingHomInProof.hyperfilterInProof_2 submoduleFrameSubalgebra (PureShimuraFromComplexityBound.powerSeriesCoefficientNorm_2 ⟨⟩) (PureShimuraFromComplexityBound.hcoordEach_3 ⟨⟩) o.toRingHomAlgebraMap
theorem plusSubMembership_2 (n : IndexMatrixCondition_2) : NumberFieldLamCondition_2 :=
  MixedShimura.PosSubmoduleEquivTendstoLocallyData.hcoordEachAddBound submoduleFrameSubalgebra
theorem plusSubMembership (n : IndexMatrixCondition_2) : ∀ S, NumberFieldSubmoduleCondition_5 S :=
  fun S => (plusSubMembership_4 n) o.valuationBoundImage o.plus o.subMembership o.overSpec o.adjoinIffSubmodule (plusSubMembership_2 n) S
theorem redPowBound (n : IndexMatrixCondition_2) : SubgroupZModModelCondition_7 :=
  MixedShimura.PosSubmoduleEquivTendstoLocallyData.addBound_54 submoduleFrameSubalgebra lieCanonicalHeights spanIdentityUniformPoints (PureShimuraFromComplexityBound.hcoordEach_3 ⟨⟩)
theorem redPowBoundMap (n : IndexMatrixCondition_2) : ∀ S, ContainsSpecialLinearCondition S → NumberFieldSubalgebraCondition_10 S :=
  fun S e => (redPowBound n) lieCanonicalHeights.red lieCanonicalHeights.powBoundInProof_36 spanIdentityUniformPoints.conj spanIdentityUniformPoints.m0 spanIdentityUniformPoints.k spanIdentityUniformPoints.isUnitEqResidue spanIdentityUniformPoints.t1 o.t2 o.t3Impl o.univPiFinset o.ltOfLeOfNeSubAddCancel spanIdentityUniformPoints.smImpl spanIdentityUniformPoints.addBound_52 (plusSubMembership_2 n) S ((hcomapRangeAevalIffMap n) S e) ((plusSubMembership n) S)
theorem withReducibleCoreConditionMap (n : IndexMatrixCondition_2) : ∀ S, ContainsSpecialLinearCondition S → SubfieldFiniteDimensionalCondition S :=
  fun S e => MixedShimura.NumberFieldFinrankCondition_4.idealMembershipSubmoduleConditionMap submoduleFrameSubalgebra lieCanonicalHeights o.monoLeRfl_3 o.betaTriMem (withReducibleInProof_3 n) (subMembershipCoreCondition n) (coreCondition_17 n) (coreCondition_45 n) (coreConditionHcomapRange n) S ((conjCoreCondition_5 n) S) ((conjCoreCondition_2 n) S) ((hcomapRangeAevalIffMap n) S e) ((plusSubMembership n) S) ((redPowBoundMap n) S e) (o.ofRealIdentity S e)
theorem clsConditionCoreConditionMap (n : IndexMatrixCondition_2) : ∀ S, ContainsSpecialLinearCondition S → BallCondition S :=
  fun S e => (clsCondition_6 n) (coreCondition_17 n) (coreCondition_14 n) (coreCondition_47 n) (coreConditionWithReducible n) S ((conjCoreCondition_2 n) S) ((withReducibleCoreConditionMap n) S e)
theorem elimCoreCondition (n : IndexMatrixCondition_2) : BallCondition_2 :=
  fun h => h.elim fun S e => (mvPolynomialBase_5 n) (coreCondition_17 n) (coreCondition_14 n) ⟨S, (clsConditionCoreConditionMap n) S e⟩
theorem rootElim_2 (n : IndexMatrixCondition_2) : SubgroupConditionCondition_3 :=
  MixedShimura.C.degCenImp 
theorem rootElim : BallCondition_2 := elimCoreCondition ⟨⟩
theorem rootInProof_4 (h : ∀ S, ContainsSpecialLinearCondition S) : ZilberPink := (PureShimuraFromComplexityBound.subgroupSubalgebraSubring ⟨⟩).elim fun S => rootElim ⟨S, h S⟩
end MixedShimura.RelationTransGenCondition
