import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.SubmoduleMatrix3
import P.SiegelModularVarieties.EtaleCoordinates.MaxIdentityPairIdentity
import P.SiegelModularVarieties.EtaleCoordinates.PolynomialMvPolynomialCondition2Congr
import P.SiegelModularVarieties.UniformizingMaps.MatrixSubalgebraSubmoduleSymDataField
import P.SiegelModularVarieties.EtaleCoordinates.SymHC
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelModularVarieties.SequenceOfBlowupsCondition
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure Core : Prop where
  u1 : U1Impl
  primrecGtUnpair : SymCondition_2
  j1Impl : LamAlgebraicNumbersCondition
  j2Impl : NumberFieldIsCMCondition
  exactsSubmoduleIdentity : IdealConditionIsOpenCondition
  hValuationSubringGtPowerSeries : submoduleMatrixIdealCondition_2
  hPowerSeriesGt : IdealConditionMatrixCondition
  sumBound : IdealConditionBlockDiagonalCondition
  hsum : BlockDiagonalMatrixCondition
  comapIdentityLeMul : MatrixPosDefCondition_5
  k1Impl : submoduleMatrix_31
  coreInProof_48 : NormedAddCommGroupNormedSpace_5
  k2Impl : DifferentiableOnMapsToCondition_2
  coreInProof_51 : DifferentiableOnMapsToCondition
  k3 : subgroupInProof_36
  c0 : addSubgroupToAffine
  coreInProof_23 : AnalyticAtInjectiveCondition
  coreInProof_58 : MvPolynomialEvalCondition_15
  coreInProof_50 : MvPolynomialEvalCondition_12
  coreInProof_20 : ZeroLocusCondition
  c1 : MvPolynomialSubgroupCondition_21
  coreInProof_10 : MvPolynomialIsConnectedCondition
  coreInProof_11 : MvPolynomialSubgroupCondition_7
  powBoundLeTrans : MvPolynomialSubgroupCondition_11
  coreInProof_9 : MvPolynomialSubgroupCondition_14
  analyticOnNhdInProof_2 : MvPolynomialSubgroupCondition_19
  analyticOnNhdInProof_3 : MvPolynomialSubgroupCondition_18
  coreInProof_29 : NormedAddCommGroupNormedSpace_3
  coreInProof_33 : existsBoundOfContinuousOnMap
  coreInProof_55 : SubgroupMvPolynomialCondition_3
  coreInProof_56 : MvPolynomialSubgroupCondition_32
  coreInProof_49 : MvPolynomialSubgroupCondition_27
  coreInProof_47 : IdealConditionMvPolynomialCondition
  coreInProof_32 : IsOpenIsConnectedCondition_3
  coreInProof_36 : IsOpenIsConnectedCondition_4
  coreInProof_8 : SubgroupLieSubalgebraCondition
  coreInProof_16 : LieSubalgebraSubmoduleCondition
  a3 : BallEncardCondition
  coreInProof_41 : TopologicalSpaceSubmoduleCondition
  coreInProof_44 : SubmoduleSingleIdentityCondition
  ackBound_2 : BallDifferentiableOnCondition
  n0 : inlInr_2
  n1 : submoduleMatrix
  coreInProof_15 : NormedAddCommGroupNormedSpace_15
  coreInProof_18 : InlInrElimCondition
  elimCondition : ElimCondition_3
  coreInProof_13 : PolynomialMvPolynomialCondition_4
  powBoundInProof_3 : InlInrSubmoduleCondition
  addLePow : SubmoduleMatrixSubmoduleCondition
  coreInProof_25 : SubmoduleMatrixSubmoduleCondition_2
  coreInProof_28 : SubmoduleSubmonoidMatrixCondition_8
  coreInProof_31 : InlInrSubmoduleMatrixCondition
  coreInProof_4 : InlInrIdealIdentityCondition
  b0Impl : constantZeroImpl
  matrixCondition_18 : MatrixCondition_31
  coreInProof_52 : InlInrSubmoduleMatrixCondition_3
  coreInProof_57 : ConstantZeroMatrixCondition
  b1Impl : InlInrSubmoduleMatrixCondition_2
  b2Impl : ConstantZeroIdealIdentityCondition
  coreInProof_19 : SubmoduleInrCondition
  coreInProof_26 : MvPowerSeriesElimCondition
  t1 : SubmoduleSubmonoidMatrixCondition_6
  t2 : T2Impl
  t3Impl : submoduleMatrix_58
structure ModelInProof : Prop where
  coreInProof_60 : NormedAddCommGroupNormedSpace_7
  coreInProof_43 : SubmoduleSymCondition_4
  coreInProof_12 : AnalyticOnNhdUnivCondition_3
  coreInProof_53 : AnalyticOnNhdUnivCondition_2
  coreInProof_59 : IdealConditionSubmoduleCondition
  coreInProof_61 : IdealConditionIntermediateField
  coreInProof_42 : IntermediateFieldInrSubmodule
  coreInProof_46 : SymInrSubmoduleCondition
  coreInProof_62 : SymSubmoduleCondition
  coreInProof_54 : SpanBoundArithmeticActionCondition_2
  coreInProof_64 : SubmoduleMatrixSpanBoundCondition_2
  maxLeMaxRightMap : SubmoduleMatrixIdealCondition
  prodEqMul : LieSubringCondition
  full : MatrixSpanBoundCondition_2
  coreInProof_38 : HscalarEmptyCondition
  f1 : hcoordEach
  f2 : NumberFieldLamCondition
  f3Impl : HscalarIdealCondition
  f5 : CardMvPolynomialCondition_2
  pairIdentity_2 : SubmoduleConditionCondition_9

theorem Core.optionEquivLeftEqZero (r : Core) : SubmoduleCondition_7 :=
  submoduleCondition_10 r.u1 r.primrecGtUnpair r.j1Impl r.j2Impl r.exactsSubmoduleIdentity r.hValuationSubringGtPowerSeries r.hPowerSeriesGt r.sumBound r.hsum r.comapIdentityLeMul r.k1Impl r.coreInProof_48 r.k2Impl r.coreInProof_51 r.k3 r.coreInProof_10 r.powBoundLeTrans r.coreInProof_9
    r.analyticOnNhdInProof_2 r.analyticOnNhdInProof_3 r.coreInProof_29 r.coreInProof_33 r.coreInProof_55 r.coreInProof_56 r.coreInProof_49 r.coreInProof_47 hconnCast submoduleMatrix_64 r.coreInProof_32 r.coreInProof_36 r.coreInProof_8 hconnRange
theorem Core.powBoundInProof_184 (r : Core) : SubmoduleSubmonoidMatrixCondition_9 :=
  powBoundInProof_417 r.optionEquivLeftEqZero r.u1 r.primrecGtUnpair r.j1Impl r.j2Impl r.exactsSubmoduleIdentity r.hValuationSubringGtPowerSeries r.c0 r.coreInProof_23 r.coreInProof_58 r.coreInProof_50 r.coreInProof_20 r.c1 r.coreInProof_11 r.coreInProof_9 r.coreInProof_8 r.coreInProof_16 r.a3
    r.coreInProof_41 r.coreInProof_44 r.n0 r.n1 r.coreInProof_15 r.coreInProof_18 r.elimCondition r.coreInProof_13 r.powBoundInProof_3 r.addLePow r.coreInProof_25 r.coreInProof_28 r.coreInProof_31 r.coreInProof_4 r.b0Impl r.matrixCondition_18 r.coreInProof_52 r.coreInProof_57 r.b1Impl
    r.b2Impl r.coreInProof_19 r.coreInProof_26 r.t1 r.t2 r.t3Impl hconnInProof coreMon hconnInProof_2
theorem Core.valuationPrimesMulVecLin (r : Core) : MvPolynomialSubgroupCondition_20 :=
  have hValuationSubringGtPowerSeries := r.hValuationSubringGtPowerSeries r.u1 r.j1Impl r.j2Impl
  ackBoundHconn r.j1Impl hValuationSubringGtPowerSeries (r.hPowerSeriesGt r.u1 r.j1Impl hValuationSubringGtPowerSeries) (r.coreInProof_47 hValuationSubringGtPowerSeries (r.coreInProof_9 (r.exactsSubmoduleIdentity r.u1))) r.coreInProof_16 r.coreInProof_41 r.ackBound_2

theorem lieSubalgebraLeCard (r : Core) (s : ModelInProof) (overSpec : CoreConditionRingEquivCondition) (maxIdentity : EtaleCoordinatesIsOpenCondition) (a2 : SiegelModularVarieties.submoduleMatrix_4) (a7 : LieVanishingIdealCondition) (loc : IsCompactSpanBoundCondition) (fill : IdealMvPolynomialCondition_4) :
    SiegelModularVarieties.SequenceOfBlowupsCondition ∧ SiegelModularVarieties.TorCondition :=
  have hValuationSubringGtPowerSeries := r.hValuationSubringGtPowerSeries r.u1 r.j1Impl r.j2Impl
  have withReducibleInProof_5 := r.exactsSubmoduleIdentity r.u1
  have coreInProof_58 := r.coreInProof_58 r.c0 r.coreInProof_23
  have c := locConn overSpec maxIdentity a2 a7 loc r.u1 r.j1Impl r.j2Impl withReducibleInProof_5 hValuationSubringGtPowerSeries r.coreInProof_32 r.coreInProof_36 (r.coreInProof_44 r.j1Impl) r.n0 s.coreInProof_60 s.coreInProof_43 s.coreInProof_12
    s.coreInProof_53 s.coreInProof_59 s.coreInProof_61 s.coreInProof_42 s.coreInProof_46 s.coreInProof_62 s.coreInProof_54 s.coreInProof_64 s.maxLeMaxRightMap s.prodEqMul s.full fullSwap hstabHc spanBoundSym
    denSym_2 submoduleDet_2 submoduleMatrix_70 maxIdentityMulPos
  ⟨maxIdentityConn maxIdentity r.j2Impl r.coreInProof_16 (r.t3Impl r.j1Impl hValuationSubringGtPowerSeries r.coreInProof_41) c.1 r.powBoundInProof_184,
    maxIdentityPairIdentity_2 maxIdentity fill r.j2Impl withReducibleInProof_5 c.2.2 c.2.1 r.optionEquivLeftEqZero r.valuationPrimesMulVecLin r.elimCondition r.coreInProof_13 (r.c1 withReducibleInProof_5 coreInProof_58 (r.coreInProof_20 coreInProof_58 r.coreInProof_50))
      (r.coreInProof_20 coreInProof_58 r.coreInProof_50) r.coreInProof_10 (r.coreInProof_11 withReducibleInProof_5) (r.coreInProof_9 withReducibleInProof_5) s.coreInProof_38 s.f1 s.f2 s.f3Impl fillHnorm mvPolynomialZeroLocus_2 s.f5 s.pairIdentity_2
      maxIdentityPairIdentity⟩

end SiegelModularVarieties.SequenceOfBlowupsCondition
