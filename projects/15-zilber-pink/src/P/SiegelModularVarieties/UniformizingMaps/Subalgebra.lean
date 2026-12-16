import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.Ext
import P.SiegelModularVarieties.EtaleCoordinates.SequenceOfBlowupsConditionCore
import P.MixedShimuraVarieties.MixedShimuraData.ConjOfAssociativeAlgebra
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem algebraMapIdentity_23 (c : SiegelModularVarieties.SequenceOfBlowupsCondition.Core) (m : SiegelModularVarieties.SequenceOfBlowupsCondition.ModelInProof) (G : DomIntegralIdentityFinFaceData) (fl : submoduleFrame) (fkImpl : ConjData) (fb : MvPolynomialSubringCondition_2) : Ext :=
  have hCore_10 : SiegelModularVarieties.SequenceOfBlowupsCondition.U1Impl := c.u1 
  have hCore_22 : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition := c.exactsSubmoduleIdentity hCore_10
  have hCore_30 : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_5 := c.analyticOnNhdInProof_2 hCore_22
  have hCore_17 : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_4 := c.analyticOnNhdInProof_3 hCore_22 hCore_30
  have hCoreIdentity_9 : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialIsConnectedCondition := c.coreInProof_10 
  have hCore_21 : SiegelModularVarieties.SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition_3 := c.powBoundLeTrans hCoreIdentity_9
  have hCoreIdentity_25 : SiegelModularVarieties.SequenceOfBlowupsCondition.AddSubgroupCardCondition := c.coreInProof_9 hCore_22
  have hCoreIdentity_23 : SiegelModularVarieties.SequenceOfBlowupsCondition.NormedAddCommGroupNormedSpace_5 := c.coreInProof_48 
  have hCore_24 : SiegelModularVarieties.SequenceOfBlowupsCondition.ModelClosedConditionCondition_2 := c.k2Impl hCoreIdentity_23
  have hCoreIdentity_40 : SiegelModularVarieties.SequenceOfBlowupsCondition.DifferentiableOnMapsToCondition := c.coreInProof_51 
  have hCore_11 : SiegelModularVarieties.SequenceOfBlowupsCondition.LamAlgebraicNumbersCondition := c.j1Impl 
  have hCore_31 : SiegelModularVarieties.SequenceOfBlowupsCondition.NumberFieldIsCMCondition := c.j2Impl 
  have hIdealConditionIdentity_3 : SiegelModularVarieties.SequenceOfBlowupsCondition.IdealCondition := c.hValuationSubringGtPowerSeries hCore_10 hCore_11 hCore_31
  have hCore_15 : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleIdealConditionCondition := c.hPowerSeriesGt hCore_10 hCore_11 hIdealConditionIdentity_3
  have hCore_18 : SiegelModularVarieties.SequenceOfBlowupsCondition.U2Impl := c.primrecGtUnpair hCore_10
  have hCoreIdentity_32 : SiegelModularVarieties.SequenceOfBlowupsCondition.NormedAddCommGroupNormedSpace_3 := c.coreInProof_29 
  have hCore_26 : SiegelModularVarieties.SequenceOfBlowupsCondition.MatrixPosDefCondition_5 := c.comapIdentityLeMul 
  have hSubmoduleMatrixIdentity_58 : SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleMatrix_9 := c.k1Impl hCore_10 hCore_18 hCore_26
  have hCoreIdentity_5 : SiegelModularVarieties.SequenceOfBlowupsCondition.NormedAddCommGroupNormedSpace_10 := c.coreInProof_33 hCore_10 hIdealConditionIdentity_3 hSubmoduleMatrixIdentity_58
  have hSubgroupIdentity_10 : SiegelModularVarieties.SequenceOfBlowupsCondition.subgroupInProof_7 := c.k3 hCoreIdentity_40
  have hCoreIdentity_44 : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_35 := c.coreInProof_55 hCore_22 hCore_17 hSubgroupIdentity_10
  have hCoreIdentity_36 : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_39 := c.coreInProof_56 hCore_21 hCore_24 hCoreIdentity_44
  have hCoreIdentity_27 : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_27 := c.coreInProof_49 
  have hCoreIdentity_34 : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_38 := c.coreInProof_47 hIdealConditionIdentity_3 hCoreIdentity_25
  have hHconnCastIdentity : SiegelModularVarieties.SequenceOfBlowupsCondition.IntermediateFieldSubgroupEquiv := hconnCast hIdealConditionIdentity_3 hCoreIdentity_32 hCoreIdentity_5 hCoreIdentity_36 hCoreIdentity_27 hCoreIdentity_34
  have hSumBoundIdentity : SiegelModularVarieties.SequenceOfBlowupsCondition.MatrixIdealConditionCondition := c.sumBound hCore_10 hCore_11 hCore_31 hIdealConditionIdentity_3 hCore_15
  have hCoreIdentity_38 : SiegelModularVarieties.SequenceOfBlowupsCondition.IsOpenIsConnectedCondition_3 := c.coreInProof_32 
  have hCoreIdentity_33 : SiegelModularVarieties.SequenceOfBlowupsCondition.LieSubalgebraSubmoduleCondition := c.coreInProof_16 
  have hCore_9 : SiegelModularVarieties.SequenceOfBlowupsCondition.BallEncardCondition := c.a3 
  have hCoreIdentity_30 : SiegelModularVarieties.SequenceOfBlowupsCondition.TopologicalSpaceSubmoduleCondition := c.coreInProof_41 
  have hAckBoundIdentity_2 : SiegelModularVarieties.SequenceOfBlowupsCondition.BallDifferentiableOnCondition := c.ackBound_2 
  have hCore_6 : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_20 := ackBoundHconn hCore_11 hIdealConditionIdentity_3 hCore_15 hCoreIdentity_34 hCoreIdentity_33 hCoreIdentity_30 hAckBoundIdentity_2
  have hCore_20 : SiegelModularVarieties.SequenceOfBlowupsCondition.BlockDiagonalMatrixCondition := c.hsum 
  have hSubmoduleMatrixIdentity_64 : SiegelModularVarieties.SequenceOfBlowupsCondition.NormedAddCommGroupNormedSpace_6 := submoduleMatrix_64 hSumBoundIdentity hCore_20 hHconnCastIdentity
  have hCoreIdentity_29 : SiegelModularVarieties.SequenceOfBlowupsCondition.IsOpenIsConnectedCondition_4 := c.coreInProof_36 
  have hCoreIdentity_10 : SiegelModularVarieties.SequenceOfBlowupsCondition.SubgroupLieSubalgebraCondition := c.coreInProof_8 
  have hSubmoduleConditionEqHconnRange : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleCondition_7 := hconnRange hCore_11 hIdealConditionIdentity_3 hSubmoduleMatrixIdentity_64 hCoreIdentity_38 hCoreIdentity_29 hCoreIdentity_10
  have hInlInrIdentity_8 : SiegelModularVarieties.SequenceOfBlowupsCondition.inlInr_2 := c.n0 
  have hElimConditionIdentity : SiegelModularVarieties.SequenceOfBlowupsCondition.ElimCondition_3 := c.elimCondition 
  have hCoreIdentity_7 : SiegelModularVarieties.SequenceOfBlowupsCondition.PolynomialMvPolynomialCondition_4 := c.coreInProof_13 
  have hCoreIdentity_17 : SiegelModularVarieties.SequenceOfBlowupsCondition.AnalyticAtInjectiveCondition := c.coreInProof_23 
  have hCore_16 : SiegelModularVarieties.SequenceOfBlowupsCondition.addSubgroupToAffine := c.c0 
  have hCoreIdentity_4 : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleCharZeroCondition_2 := c.coreInProof_58 hCore_16 hCoreIdentity_17
  have hCoreIdentity_42 : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialEvalCondition_12 := c.coreInProof_50 
  have hCoreIdentity_37 : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialEvalCondition_16 := c.coreInProof_20 hCoreIdentity_4 hCoreIdentity_42
  have hCore_7 : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialAlgebraicNumbers := c.c1 hCore_22 hCoreIdentity_4 hCoreIdentity_37
  have hHcoordEachIdentity_3 : SiegelModularVarieties.SequenceOfBlowupsCondition.hcoordEach := m.f1 
  have hCore_25 : SiegelModularVarieties.SequenceOfBlowupsCondition.NumberFieldLamCondition := m.f2 
  have hHscalarIdentity : SiegelModularVarieties.SequenceOfBlowupsCondition.hscalarImpl := m.f3Impl hCoreIdentity_9 hCoreIdentity_37
  have hCoreIdentity_16 : SiegelModularVarieties.SequenceOfBlowupsCondition.NormedAddCommGroupNormedSpace_7 := m.coreInProof_60 
  have hCoreIdentity_19 : SiegelModularVarieties.SequenceOfBlowupsCondition.IntermediateFieldAnalyticAtCondition := m.coreInProof_43 hCoreIdentity_16
  have hCoreIdentity_8 : SiegelModularVarieties.SequenceOfBlowupsCondition.IntermediateFieldInrSubmodule := m.coreInProof_42 
  have hCoreIdentity_6 : SiegelModularVarieties.SequenceOfBlowupsCondition.AnalyticOnNhdUnivCondition_2 := m.coreInProof_53 
  have hSrcTgtIdentity : SiegelModularVarieties.SequenceOfBlowupsCondition.CoreConditionIntermediateField := m.coreInProof_46 G.srcTgt hCore_31 hCore_22 hCoreIdentity_19 hCoreIdentity_6
  have hDenSymIdentity : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleDenCondition_3 := denSym_2 hCore_10 hCore_22
  have hCoreIdentity_28 : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleSymCondition := m.coreInProof_12 hCoreIdentity_19
  have hCoreIdentity_15 : SiegelModularVarieties.SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition := c.coreInProof_11 hCore_22
  have hConstantZeroIdentity_7 : SiegelModularVarieties.SequenceOfBlowupsCondition.constantZeroImpl := c.b0Impl 
  have hMatrixConditionIdentity_24 : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPowerSeriesCondition_2 := c.matrixCondition_18 hCore_10 hCore_18
  have hCore_23 : SiegelModularVarieties.SequenceOfBlowupsCondition.B2Impl := c.b2Impl hCore_10 hCore_18 hConstantZeroIdentity_7 hMatrixConditionIdentity_24
  have hCore_8 : SiegelModularVarieties.SequenceOfBlowupsCondition.LieCastCondition := c.t1 hCore_10 hCoreIdentity_25
  have hSubmoduleMatrixIdentity_114 : SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleMatrix := c.n1 
  have hCoreIdentity_24 : SiegelModularVarieties.SequenceOfBlowupsCondition.IsOpenAnalyticOnNhdCondition_3 := c.coreInProof_15 hCoreIdentity_17
  have hCoreIdentity_11 : SiegelModularVarieties.SequenceOfBlowupsCondition.NormedAddCommGroupNormedSpace_9 := c.coreInProof_18 hInlInrIdentity_8
  have hCore_29 : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleSubmonoidMatrixCondition := c.addLePow hSubmoduleMatrixIdentity_114 hCoreIdentity_24 hCoreIdentity_11 hElimConditionIdentity
  have hCoreIdentity_31 : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleSubmonoidMatrixCondition_2 := c.coreInProof_25 hCore_16 hSubmoduleMatrixIdentity_114 hCoreIdentity_7
  have hCoreIdentity_21 : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleSubmonoidMatrixCondition_3 := c.coreInProof_28 hCore_10 hCoreIdentity_17
  have hPowBoundIdentity_15 : SiegelModularVarieties.SequenceOfBlowupsCondition.AlgebraicNumbersIsCMCondition_2 := c.powBoundInProof_3 hInlInrIdentity_8 hCoreIdentity_7
  have hCoreIdentity_14 : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleSubmonoidMatrixCondition_7 := c.coreInProof_31 hInlInrIdentity_8 hSubmoduleMatrixIdentity_114 hCoreIdentity_24 hCoreIdentity_11 hPowBoundIdentity_15
  have hCoreIdentity_41 : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleSubmonoidMatrixCondition_4 := c.coreInProof_4 hCore_10 hCore_18 hInlInrIdentity_8 hCoreIdentity_24 hCoreIdentity_11 hPowBoundIdentity_15
  have hCoreIdentity_12 : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPowerSeriesCondition_3 := c.coreInProof_52 hCore_10 hInlInrIdentity_8 hSubmoduleMatrixIdentity_114
  have hCoreIdentity_43 : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPowerSeriesCondition_4 := c.coreInProof_57 hConstantZeroIdentity_7
  have hCore_27 : SiegelModularVarieties.SequenceOfBlowupsCondition.B1Impl := c.b1Impl hInlInrIdentity_8 hSubmoduleMatrixIdentity_114 hMatrixConditionIdentity_24 hCoreIdentity_12 hCoreIdentity_43
  have hCoreIdentity_18 : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPowerSeriesToRealCondition := c.coreInProof_19 hCore_10
  have hCoreIdentity_22 : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPowerSeriesElimCondition := c.coreInProof_26 
  have hFillHnormIdentity : SiegelModularVarieties.SequenceOfBlowupsCondition.FrameCondition_2 := fillHnorm G.f.conjInProof_12 hCore_25
  ⟨hCore_22, hCore_17, hCore_21, hCoreIdentity_25, hCore_24, hCoreIdentity_9, hCoreIdentity_40, hCore_11, hCore_31, hIdealConditionIdentity_3, hCore_10, hCore_15, hCore_18, hCoreIdentity_32, hHconnCastIdentity, hSumBoundIdentity, hCoreIdentity_38, hCoreIdentity_33, hCore_9, 
    hCore_6, fl.extInProof_7, fl.extInProof_10, G.f.coeffX, fl.extInProof_8, G.f.coeffX_6, fl.extInProof_9, fl.extInProof_20, fl.extInProof_23, hSubmoduleConditionEqHconnRange, G.f.conjInProof_48, G.f.coeffX_10, 
    G.f.conjInProof_47, hInlInrIdentity_8, G.f.coeffX_14, G.f.coefficientNormInProof_4, fb.hB1, fl.extInProof_3, fb.extInProof_2, fb.extInProof_5, G.f.submoduleMatrix_17, hElimConditionIdentity, hCoreIdentity_7, hCoreIdentity_17, hCore_7, hHcoordEachIdentity_3, hCore_25, 
    hHscalarIdentity, fb.extInProof_26, hCoreIdentity_19, hCoreIdentity_8, hSrcTgtIdentity, hDenSymIdentity, G.f.conjInProof_12, fb.extInProof_13, hCoreIdentity_28, hCoreIdentity_15, hCore_23, hCore_8, hSubmoduleMatrixIdentity_114, hCore_29, hCoreIdentity_31, hCoreIdentity_21, 
    hCoreIdentity_14, hCoreIdentity_41, hCore_27, hCoreIdentity_18, hCoreIdentity_22, fl.extInProof_12, hFillHnormIdentity, hMatrixConditionIdentity_24, hCore_16, hPowBoundIdentity_15, fl.extInProof_28, fkImpl.extInProof_83⟩

theorem subalgebraInProof_142 (r : TruncCarrier) (c : SiegelModularVarieties.SequenceOfBlowupsCondition.Core) (m : SiegelModularVarieties.SequenceOfBlowupsCondition.ModelInProof) (G : DomIntegralIdentityFinFaceData) (fl : submoduleFrame) (fkImpl : ConjData) (fb : MvPolynomialSubringCondition_2) :
    subalgebraInProof_13 ∧ MvPolynomialSymCondition ∧ SubmoduleSubmoduleLieCondition ∧ BinaryPolynomialIsAlgClosedCondition :=
  have h := idealCondition_7 r (algebraMapIdentity_23 c m G fl fkImpl fb)
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2⟩, h.2⟩

end OptimalSubvarieties.UniformizingMaps
