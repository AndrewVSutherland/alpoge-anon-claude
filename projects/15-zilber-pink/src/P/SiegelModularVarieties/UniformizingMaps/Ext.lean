import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.SubalgebraSubmoduleMatrixSymData
import P.SiegelModularVarieties.UniformizingMaps.GoodValuationBound
import P.SiegelModularVarieties.UniformizingMaps.GoodGerm
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure TruncCarrier : Prop where
  extInProof_42 : MvPolynomialSubgroupCondition_25
  extInProof_53 : MvPolynomialAnalyticOnNhdCondition_2
  extInProof_36 : MvPolynomialSubgroupCondition_22
  extInProof_45 : DifferentiableOnExpCondition_2
  extInProof_71 : AnalyticOnNhdMapsToCondition_6
  extInProof_41 : IdealConditionMatrixCondition_2
  extInProof_25 : AnalyticOnNhdCondition
  hHV : IdealConditionFromBlocksCondition
  hHT : SubIffHscalarCondition
  extInProof_58 : MvPolynomialSubgroupCondition_47
  extInProof_22 : LiftExpConditionCondition
  extInProof_4 : AlgebrConditionCondition
  extInProof_81 : MvPolynomialSubgroupCondition_46
  extInProof_85 : SubmoduleConditionMvPolynomial
  extInProof_89 : SubmoduleConditionTorsionPoints
  torsionPoints_3 : TorsionPointsImpl
  extInProof_66 : TorsionPointsSubmoduleCondition_2
  extInProof_87 : IdealConditionCondition_3
  extInProof_16 : SubmoduleMatrixCondition_4
  extInProof_64 : StabSubringCondition_5
  extInProof_54 : StabSubringCondition_6
  extInProof_80 : IdealConditionSubringCondition
  extInProof_75 : SubringSubmoduleCondition_5
  hD0 : TorsionPointsSubmoduleCondition
  extInProof_60 : SubringStabCondition_2
  hW1Impl : StabSubringCondition
  extInProof_55 : SubalgebraSubringCondition_4
  extInProof_51 : IdealConditionRangeCondition
  hW2Impl : SubringSubalgebraCondition_10
  intCard_3 : intCard_2
  extInProof_57 : HImageDisjointSubmoduleCondition
  extInProof_77 : MatrixMorGtCondition_2
  extInProof_88 : MatrixMorGtCondition
  extInProof_56 : MvPolynomialSymCondition_2
  extInProof_93 : LieMvPolynomialCondition_6
  extInProof_74 : IdealConditionLieCondition
  extInProof_112 : IdealConditionCoreConditionCondition
  extInProof_65 : MvPolynomialSubgroupCondition_48
  extInProof_84 : InlInrSubgroupCondition
  extInProof_61 : LieSubmoduleCondition_5
  extInProof_69 : LieSubmoduleCondition_6
  extInProof_70 : SymMvPolynomialCondition
  extInProof_78 : LieSubmoduleCondition_7
  extInProof_72 : SubmoduleMvPolynomialCondition_6
  extInProof_67 : IsWeightedHomogeneousCondition_2
  extInProof_39 : PolynomialDifferentiableCondition
  extInProof_38 : IsOpenConvexCondition_2
  extInProof_40 : MvPolynomialElimCardCondition
  extInProof_17 : IdealConditionValuationCondition
  extInProof_24 : SubmoduleSpanBoundCondition_2
  extInProof_37 : SubmoduleMatrixExpCondition
  extInProof_43 : MatrixIsPreconnectedCondition_3
  extInProof_50 : ElimConditionHcoordEachCondition_2
  extInProof_33 : SubmoduleInrSubmoduleCondition_2
  extInProof_49 : SubmoduleAddCasesCondition
  extInProof_27 : MatrixSubmoduleCondition_14
  extInProof_47 : SubmoduleAnalyticOnNhdCondition_2
  extInProof_76 : IsOpenDifferentiableOnCondition_2
  extInProof_52 : InlInrMatrixCondition
  symCondition : SymCondition_8
  extInProof_59 : MvPolynomialCondition_11
  indepCondition_7 : IndepCondition_2
  extInProof_15 : IndepConditionSubfieldCondition
  extInProof_116 : SubfieldAlgebraicIndependent_4
  extInProof_121 : MatrixInjectiveCondition_3
  extInProof_105 : SubfieldMatrixCondition_4
  extInProof_113 : SubfieldAlgebraicIndependent_3
  extInProof_6 : SubfieldMatrixCondition_3
  extInProof_114 : SubalgebraPrimeCondition_4
  extInProof_119 : InlInrInrCondition
  extInProof_117 : InrLinearIndependentCondition
  extInProof_115 : IndepConditionInlInrCondition
structure Ext : Prop where
  extInProof_86 : SubmoduleSubalgebraSubringCondition
  extInProof_73 : MvPolynomialSubgroupCondition_4
  hMap_19 : MatrixIntermediateFieldCondition_3
  frameInProof_28 : AddSubgroupCardCondition
  hK2 : ModelClosedConditionCondition_2
  extInProof_90 : MvPolynomialIsConnectedCondition
  extInProof_62 : DifferentiableOnMapsToCondition
  hJ1 : LamAlgebraicNumbersCondition
  hJ2 : NumberFieldIsCMCondition
  idealCondition : IdealCondition
  extInProof : U1Impl
  extInProof_18 : SubmoduleIdealConditionCondition
  hU2Impl : U2Impl
  extInProof_95 : NormedAddCommGroupNormedSpace_3
  extInProof_14 : IntermediateFieldSubgroupEquiv
  extInProof_94 : MatrixIdealConditionCondition
  extInProof_98 : IsOpenIsConnectedCondition_3
  extInProof_46 : LieSubalgebraSubmoduleCondition
  hA3 : SiegelModularVarieties.SequenceOfBlowupsCondition.BallEncardCondition
  extInProof_100 : MvPolynomialSubgroupCondition_20
  extInProof_7 : SubringSubalgebraCondition
  extInProof_10 : CharZeroSymplecticGroupCondition
  hL2 : TendstoFilterCondition
  extInProof_8 : MorGtIsSymmCondition
  frameInProof_20 : SymplecticGroupSubDepCondition
  extInProof_9 : DetMatrixCondition
  extInProof_20 : SubDerivationCondition
  extInProof_23 : IsSymmSubDepCondition
  submoduleCondition_26 : SubmoduleCondition_7
  hL3 : SubmoduleFinrankCondition
  frameInProof_13 : LieSubmoduleSubmoduleCondition
  extInProof_92 : SiegelModularVarieties.C2Impl
  inlInr : inlInr_2
  frameInProof_10 : LieSubmoduleCondition
  hL1Impl : coefficientNormImpl
  extInProof_63 : OptimalSubvarieties.B1Impl
  extInProof_3 : LieIntegralBoundCondition
  extInProof_2 : MBImpl
  extInProof_5 : IsDomainHenselianLocalRingCondition
  submoduleMatrix_88 : SiegelModularVarieties.submoduleMatrix_4
  elimCondition_5 : ElimCondition_3
  extInProof_32 : PolynomialMvPolynomialCondition_4
  extInProof_31 : AnalyticAtInjectiveCondition
  extInProof_82 : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialAlgebraicNumbers
  hF1Impl : hcoordEach
  hMap_2 : NumberFieldLamCondition
  hmapSpan : hscalarImpl
  extInProof_26 : IdealMvPolynomialCondition_3
  extInProof_44 : IntermediateFieldAnalyticAtCondition
  extInProof_34 : IntermediateFieldInrSubmodule
  extInProof_48 : CoreConditionIntermediateField
  extInProof_91 : SubmoduleDenCondition_3
  extInProof_30 : IdealMvPolynomialCondition_4
  extInProof_13 : SubMembershipValuationCondition
  extInProof_35 : SubmoduleSymCondition
  extInProof_96 : SiegelModularVarieties.SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition
  hB2 : B2Impl
  extInProof_99 : SiegelModularVarieties.SequenceOfBlowupsCondition.LieCastCondition
  hN1 : submoduleMatrix
  extInProof_19 : SubmoduleSubmonoidMatrixCondition
  extInProof_108 : SubmoduleSubmonoidMatrixCondition_2
  extInProof_111 : SubmoduleSubmonoidMatrixCondition_3
  extInProof_110 : SubmoduleSubmonoidMatrixCondition_7
  extInProof_21 : SubmoduleSubmonoidMatrixCondition_4
  extInProof_120 : SiegelModularVarieties.SequenceOfBlowupsCondition.B1Impl
  extInProof_97 : MvPowerSeriesToRealCondition
  extInProof_101 : MvPowerSeriesElimCondition
  extInProof_12 : LieSubmoduleSubmoduleCondition_4
  frameCondition_2 : FrameCondition_2
  extInProof_102 : MvPowerSeriesCondition_2
  extInProof_122 : SiegelModularVarieties.SequenceOfBlowupsCondition.addSubgroupToAffine
  extInProof_11 : AlgebraicNumbersIsCMCondition_2
  extInProof_28 : IsOpenIsConnectedCondition_5
  extInProof_83 : MvPolynomialSpanBoundCondition

theorem idealCondition_7 (r : TruncCarrier) (e : Ext) : (ValuationConditionDifferentiableOn ∧ MetricBallCondition_6 ∧ ClosedConditionLieCondition ∧ ClsCondition_2) ∧ MvPolynomialSymCondition ∧ SubmoduleSubmoduleLieCondition ∧ BinaryPolynomialIsAlgClosedCondition :=
  have extInProof_76 : IsOpenDifferentiableOnCondition_2 := r.extInProof_76
  have extInProof_40 : MvPolynomialElimCardCondition := r.extInProof_40
  have extInProof_17 : OfAddZModCondition := r.extInProof_17 e.idealCondition e.extInProof_63
  have extInProof_38 : IsOpenConvexCondition_2 := r.extInProof_38
  have extInProof_24 : ValuationConditionSymCondition := r.extInProof_24 e.hL2 e.extInProof_10 e.extInProof_8 e.extInProof_9 e.extInProof_3 e.extInProof_86 e.extInProof_2 e.extInProof_5 extInProof_38 extInProof_40 extInProof_17
  have extInProof_39 : PolynomialDifferentiableCondition := r.extInProof_39
  have extInProof_42 : MvPolynomialSubgroupCondition_12 := r.extInProof_42 e.extInProof_86 e.extInProof_73
  have extInProof_36 : MvPolynomialAnalyticOnNhdCondition := r.extInProof_36 e.extInProof_90
  have extInProof_45 : MvPolynomialSubgroupCondition_29 := r.extInProof_45 e.extInProof_86 e.extInProof_90 extInProof_42 extInProof_36
  have extInProof_50 : MatrixIsPreconnectedCondition_2 := r.extInProof_50 e.elimCondition_5 e.extInProof_32 e.extInProof_31 e.extInProof_82 e.hF1Impl e.hMap_2 e.hmapSpan extInProof_39 extInProof_45
  have extInProof_47 : SubmoduleAnalyticOnNhdCondition_2 := r.extInProof_47
  have symCondition : MatrixIsPreconnectedCondition := r.symCondition e.extInProof_30 e.extInProof_31 e.hMap_2
  have conjInProof_22 : ValuationConditionDifferentiableOn := pairIdentityValuationBound_2 e.extInProof_2 e.inlInr extInProof_76 extInProof_40 extInProof_17 extInProof_24 extInProof_50 extInProof_47 symCondition
  have extInProof_77 : SubmoduleSymCondition_2 := r.extInProof_77 e.extInProof e.hU2Impl
  have extInProof_74 : LieMvPolynomialCondition_2 := r.extInProof_74 e.idealCondition e.frameInProof_28 e.extInProof_9 extInProof_77
  have extInProof_37 : SubmoduleSpanBoundCondition := r.extInProof_37 e.submoduleMatrix_88 e.hJ2 e.extInProof_86
  have extInProof_41 : AnalyticOnNhdMapsToCondition_2 := r.extInProof_41 e.hJ1 e.hJ2 e.idealCondition e.extInProof_62
  have extInProof_43 : FiniteDimensionalNumberField := r.extInProof_43 e.extInProof_8 extInProof_41
  have extInProof_33 : ValuationConditionContainsSpecial := r.extInProof_33 e.extInProof_63 extInProof_38 extInProof_17 extInProof_37 extInProof_43 extInProof_50
  have extInProof_49 : SubmoduleInrSubmoduleCondition := r.extInProof_49 e.extInProof_26 e.extInProof_44 e.extInProof_34 e.extInProof_48
  have extInProof_27 : ValuationConditionSubgroupCondition := r.extInProof_27 e.hL2 e.extInProof_10 e.extInProof_8 e.extInProof_86 e.extInProof_91 e.extInProof_63 e.extInProof_2 extInProof_17 extInProof_49
  have hInlInrIdentity : MatrixSubmoduleCondition_10 := submoduleMatrix_72 e.extInProof_86 e.extInProof_91 e.inlInr
  have extInProof_52 : SubmonoidMatrixSubmoduleCondition := r.extInProof_52 e.inlInr extInProof_47
  have hInfinitePlaceIdentity_7 : SymCondition := goodValuationBound e.extInProof_13 e.extInProof_63 e.extInProof_2 e.extInProof_35 extInProof_17 extInProof_24 extInProof_33 extInProof_49 extInProof_27 hInlInrIdentity extInProof_52 symCondition
  have extInProof_59 : MvPolynomialCondition_11 := r.extInProof_59
  have hHV : ArithmeticUnivCondition := r.hHV e.extInProof e.hJ1 e.idealCondition e.extInProof_18
  have hHT : AffineHeightInlIdentityCondition := r.hHT e.idealCondition
  have extInProof_85 : MvPolynomialSubgroupCondition_37 := r.extInProof_85 hHV hHT e.extInProof_14
  have extInProof_89 : SubmoduleCondition_13 := r.extInProof_89 e.extInProof_94 hHV hHT e.extInProof_98 extInProof_85
  have extInProof_87 : MvPolynomialSubgroupCondition_33 := r.extInProof_87 e.hJ1 e.idealCondition e.extInProof_46 e.hA3 e.extInProof_100
  have extInProof_88 : MatrixMorGtCondition := r.extInProof_88
  have extInProof_56 : MvPolynomialCondition_12 := r.extInProof_56 e.hL2 e.extInProof_10 e.extInProof_8 e.extInProof_86 extInProof_41 extInProof_77 extInProof_88
  have extInProof_58 : PrimrecSubringCondition := r.extInProof_58 hHV hHT
  have extInProof_22 : MvPolynomialSubgroupCondition_6 := r.extInProof_22 e.frameInProof_28
  have extInProof_4 : SSImpl := r.extInProof_4 e.extInProof e.hU2Impl e.idealCondition e.extInProof_95 e.extInProof_14 extInProof_22
  have extInProof_81 : MvPolynomialSubgroupCondition_30 := r.extInProof_81 hHT extInProof_58 extInProof_4
  have extInProof_16 : SubmoduleMatrixCondition_4 := r.extInProof_16
  have extInProof_75 : SubringSubmoduleCondition_5 := r.extInProof_75
  have extInProof_64 : SubringStabCondition := r.extInProof_64 e.hJ1 extInProof_41
  have extInProof_53 : MvPolynomialSubgroupCondition_9 := r.extInProof_53 e.hMap_19 e.frameInProof_28 e.hK2 extInProof_42
  have extInProof_25 : MatrixPosDefCondition_4 := r.extInProof_25 e.extInProof
  have extInProof_54 : StabSubringCondition_3 := r.extInProof_54 hHV hHT extInProof_4
  have extInProof_80 : StabSubringCondition_4 := r.extInProof_80 e.extInProof e.hJ1 e.idealCondition e.extInProof_18 extInProof_53 extInProof_25 extInProof_22 extInProof_54
  have torsionPoints_3 : TorsionPointsImpl := r.torsionPoints_3
  have hD0 : D0Impl := r.hD0 torsionPoints_3 extInProof_81 extInProof_75 extInProof_64 extInProof_80
  have extInProof_60 : SubmoduleSpanCondition_21 := r.extInProof_60 extInProof_22 extInProof_89
  have hW1Impl : uniformPointsIffValuationSubring := r.hW1Impl extInProof_81 extInProof_16 extInProof_75 extInProof_64 extInProof_80 hD0 extInProof_60
  have extInProof_71 : DifferentiableOnExpCondition := r.extInProof_71 e.extInProof_62
  have extInProof_55 : StabSubringCondition_2 := r.extInProof_55 e.hJ1 extInProof_89 extInProof_54
  have extInProof_51 : IsOpenDifferentiableOnCondition_3 := r.extInProof_51 e.extInProof e.hJ1 e.idealCondition extInProof_41 extInProof_53 extInProof_71 extInProof_22 extInProof_89 extInProof_55
  have hW2Impl : IsOpenConvexCondition := r.hW2Impl extInProof_81 extInProof_89 extInProof_16 extInProof_64 extInProof_51
  have extInProof_66 : SubmoduleCondition_39 := r.extInProof_66 torsionPoints_3
  have intCard_3 : BinaryPolynomialIsAlgClosedCondition := r.intCard_3 torsionPoints_3 extInProof_66
  have extInProof_57 : SubmoduleAdjoinCondition := r.extInProof_57 e.extInProof_7 e.extInProof_10 torsionPoints_3 intCard_3
  have hFrameIdentity_9 : MvPolynomialSymCondition := monSpanBound e.hL2 e.frameInProof_20 e.extInProof_7 e.extInProof_10 e.extInProof_8 e.extInProof_9 e.extInProof_20 e.extInProof_23 e.extInProof_86 e.submoduleCondition_26 e.extInProof_100 extInProof_89 extInProof_87 extInProof_56 hW1Impl hW2Impl extInProof_57
  have extInProof_65 : CharZeroIsAlgClosedCondition := r.extInProof_65 e.hL2 e.frameInProof_13 e.frameInProof_20 e.extInProof_92 e.extInProof_10 e.extInProof_8
  have extInProof_84 : MvPolynomialSubgroupCondition_40 := r.extInProof_84 e.extInProof e.inlInr e.frameInProof_28 extInProof_45
  have extInProof_61 : SubgroupLieCondition := r.extInProof_61 e.hL3 e.frameInProof_10 e.extInProof_10
  have extInProof_69 : LieSubmoduleCondition_2 := r.extInProof_69 e.extInProof e.hU2Impl e.extInProof_7
  have extInProof_70 : MvPolynomialSubgroupCondition := r.extInProof_70 e.hL1Impl e.frameInProof_10
  have extInProof_78 : LieToCCondition := r.extInProof_78 e.hL3 e.frameInProof_10
  have extInProof_72 : LieSubmoduleCondition_4 := r.extInProof_72 e.extInProof_7 e.extInProof_9 e.extInProof_23 extInProof_70 extInProof_78
  have extInProof_67 : HImageDisjointAckConditionCondition := r.extInProof_67 e.extInProof_7 e.extInProof_10 e.extInProof_9 e.extInProof_20 extInProof_72
  have hRootFixIdentity : SubfieldAddSubmonoidCondition := rootFix e.extInProof e.extInProof_82 e.extInProof_96 e.hB2 e.extInProof_99 extInProof_59 extInProof_39 hFrameIdentity_9 extInProof_65 extInProof_84 extInProof_61 extInProof_69 extInProof_67
  have conjInProof_26 : MetricBallCondition_6 := germAtlas e.hN1 e.extInProof_19 e.extInProof_108 e.extInProof_111 e.extInProof_110 e.extInProof_21 e.extInProof_120 e.extInProof_97 e.extInProof_101 e.extInProof_12 extInProof_74 hInfinitePlaceIdentity_7 hRootFixIdentity
  have hHmapSpanIdentity : IdealMvPolynomialCondition_16 := mvPolynomialZeroLocus e.elimCondition_5 e.extInProof_32 e.extInProof_82 e.extInProof_96 e.frameInProof_28 e.hF1Impl e.hmapSpan e.frameCondition_2
  have extInProof_93 : SubmoduleSubmoduleLieCondition := r.extInProof_93 e.hL2 e.hL3 e.frameInProof_20 e.extInProof_7 e.extInProof_10 e.extInProof_9 e.extInProof_20 e.extInProof_23
  have conjInProof_36 : ClosedConditionLieCondition := goodPairIdentity e.extInProof_13 e.extInProof_3 e.extInProof_2 e.extInProof_5 e.extInProof_86 extInProof_40 extInProof_24 extInProof_39 hHmapSpanIdentity hFrameIdentity_9 extInProof_93
  have extInProof_112 : UltrafilterDerivationCondition := r.extInProof_112 e.idealCondition e.extInProof_9 extInProof_77
  have indepCondition_7 : IndepCondition_2 := r.indepCondition_7
  have extInProof_15 : SubfieldAlgebraicIndependent_2 := r.extInProof_15 indepCondition_7
  have extInProof_116 : SubfieldAlgebraicIndependent_4 := r.extInProof_116
  have extInProof_121 : SubfieldPolynomialCondition := r.extInProof_121 e.extInProof_31
  have extInProof_113 : SubfieldMatrixCondition_5 := r.extInProof_113 extInProof_15
  have extInProof_6 : subringWittVector_2 := r.extInProof_6 extInProof_15
  have extInProof_114 : SubmoduleMeasureCondition := r.extInProof_114 e.extInProof extInProof_15 extInProof_6
  have extInProof_119 : MvPowerSeriesHasSumCondition := r.extInProof_119 e.extInProof e.hU2Impl e.inlInr e.extInProof_102
  have extInProof_117 : InrLinearIndependentCondition := r.extInProof_117
  have extInProof_105 : MatrixInjectiveCondition_4 := r.extInProof_105 e.extInProof_86 e.extInProof_31
  have extInProof_115 : SubmonoidMatrixSubfieldCondition := r.extInProof_115 e.extInProof e.hU2Impl e.extInProof_122 e.extInProof_11 e.extInProof_97 indepCondition_7 extInProof_15 extInProof_105
  have clsCondition : ClsCondition_2 := goodGerm e.hL2 e.frameInProof_20 e.extInProof_10 e.extInProof_3 e.extInProof_20 e.extInProof_12 e.extInProof_28 e.extInProof_83 e.extInProof_13 e.extInProof_2 e.inlInr extInProof_74 extInProof_112 extInProof_93 hInfinitePlaceIdentity_7 hRootFixIdentity extInProof_15 extInProof_116 extInProof_121 extInProof_113 extInProof_114 extInProof_119 extInProof_117 extInProof_115
  ⟨⟨conjInProof_22, conjInProof_26, conjInProof_36, clsCondition⟩, hFrameIdentity_9, extInProof_93, intCard_3⟩

end OptimalSubvarieties.UniformizingMaps
