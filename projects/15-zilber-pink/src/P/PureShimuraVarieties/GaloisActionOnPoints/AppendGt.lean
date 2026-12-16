import P.PureShimuraVarieties.GaloisActionOnPoints.MemOfSupersetInterMemNhdsWithin
import P.PureShimuraVarieties.GaloisActionOnPoints.PowIdentity
import P.PureShimuraVarieties.GaloisActionOnPoints.AnalyticOnNhdMetricCondition
import P.PureShimuraVarieties.GaloisActionOnPoints.CenterInvariant2
import P.PureShimuraVarieties.GaloisActionOnPoints.SinCos
import P.PureShimuraVarieties.GaloisActionOnPoints.HasDerivAtPiOfReal
import P.PureShimuraVarieties.GaloisActionOnPoints.OfRealHomMulVecInjective
import P.PureShimuraVarieties.GaloisActionOnPoints.BijFinSuccEquiv
import P.PureShimuraVarieties.GaloisActionOnPoints.EventuallyEqOfMemEqOn
import P.PureShimuraVarieties.GaloisActionOnPoints.ExpBound
import P.PureShimuraVarieties.GaloisActionOnPoints.StarTrace
import P.PureShimuraVarieties.GaloisActionOnPoints.IntermediateFieldEqTop
import P.PureShimuraVarieties.GaloisActionOnPoints.SinCos2
import P.PureShimuraVarieties.GaloisActionOnPoints.OfRealMulNonsingInvCancelRight
import P.PureShimuraVarieties.GaloisActionOnPoints.DvdMulRightOfRealHom
import P.PureShimuraVarieties.GaloisActionOnPoints.VanishingIdealEqIdeal
import P.PureShimuraVarieties.GaloisActionOnPoints.EqOfNhdsAnalyticAt
import P.PureShimuraVarieties.GaloisActionOnPoints.FStar
import P.PureShimuraVarieties.GaloisActionOnPoints.Lam
import P.PureShimuraVarieties.GaloisActionOnPoints.MapRingHomEqG
import P.PureShimuraVarieties.GaloisActionOnPoints.MatrixOfId
import P.PureShimuraVarieties.GaloisActionOnPoints.EventuallyEqAnalyticAt
import P.PureShimuraVarieties.GaloisActionOnPoints.PosOfDvdOfPosIsPreconnectedConnectedComponentIn
import P.PureShimuraVarieties.GaloisActionOnPoints.ValuationLePow
import P.PureShimuraVarieties.GaloisActionOnPoints.SubmoduleSubmodule
import P.PureShimuraVarieties.GaloisActionOnPoints.NodalNatDegreeNodal
import P.PureShimuraVarieties.GaloisActionOnPoints.SubtypeEqIdeal
import P.PureShimuraVarieties.GaloisActionOnPoints.MaxFactorial
import P.PureShimuraVarieties.GaloisActionOnPoints.OpTendstoUniformlyOn
import P.PureShimuraVarieties.GaloisActionOnPoints.SubIdentityEval
import P.PureShimuraVarieties.GaloisActionOnPoints.BijVectorField
import P.PureShimuraVarieties.GaloisActionOnPoints.InvFunOnTendstoUniformlyOnIff
import P.PureShimuraVarieties.GaloisActionOnPoints.AdjoinRootCharpoly
import P.PureShimuraVarieties.GaloisActionOnPoints.Shift
import P.PureShimuraVarieties.GaloisActionOnPoints.CenterInvariant3
import P.PureShimuraVarieties.GaloisActionOnPoints.LaurentSeries
import P.PureShimuraVarieties.GaloisActionOnPoints.StatementEqProofType
set_option autoImplicit false
namespace PureShimura.GaloisActionOnPoints

theorem powIdentitySubringCondition (_ : SiegelModularVarieties.F.SubfieldCountableCondition) (_ : SiegelModularVarieties.F.SubfieldCountableCondition_2) (_ : SiegelModularVarieties.F.colIdentityMemValuationSubring) (_ : SiegelModularVarieties.F.submoduleMatrix_9) (_ : SiegelModularVarieties.matrixInProof_59) (_ : SiegelModularVarieties.NumberFieldIndepConditionCondition) (_ : SiegelModularVarieties.NumberFieldFinrankCondition_7) (_ : Lie.PtsBijOnCondition) (_ : Lie.TailGtPolynomialCondition)
    (_ : N.EqvSymCondition) (_ : N.SubfieldCountableCondition) (_ : N.NumberFieldSubmoduleCondition) (_ : F.CanonicalHeightsImpl) (_ : F.LieSubmoduleCondition) (_ : F.LieValuationPrimesCondition) (_ : F.LieClosureCondition) (_ : F.C2Impl) (_ : F.IsCompactRelBoundCondition) (_ : AutomorphicForms.BasisAevalIdentityCondition) (_ : AutomorphicForms.SubalgebraCastGtCondition)
    (_ : AutomorphicForms.AtTopDetCondition) (_ : AutomorphicForms.IntermediateFieldAdjoinCondition.CardLinearIndependentCondition) (_ : MonodromyFramework.BasisDifferentiableCondition) (_ : MonodromyFramework.CharZeroCardCondition) (_ : mvPolynomialInProof_2.OneCardCondition) (_ : mvPolynomialInProof_2.SubMembershipClosedCondition) (_ : mvPolynomialInProof_2.BaseConditionDistBoundCondition) (_ : SubmoduleIsHomogeneousCondition) (_ : SubringBaseCondition) (_ : TorCondition)
    (_ : CharZeroFamCondition) : AnalyticAtIsLinearMapCondition ∧ IdealCondition_2 := by
  have : NumberFieldSubfieldCondition := by apply PureShimura.GaloisActionOnPoints.IsEpiEqMk'IffMulEqTheory.pow <;> assumption
  have : MvPolynomialSubgroupCondition_10 := by apply PureShimura.GaloisActionOnPoints.MemIInfFiniteTendstoIInfTheory.isOpenMemTarget <;> assumption
  have : BSImpl := by apply PureShimura.GaloisActionOnPoints.IsHomogeneousXEvalXTheory.powIdentity_2 <;> assumption
  have : SubringCondition_9 := by apply PureShimura.GaloisActionOnPoints.SmulRightLFderivNegTheory.subringCondition_3 <;> assumption
  have : ElimValuationSubringCondition := by apply PureShimura.GaloisActionOnPoints.CoprimeSupportSupMatrixToEData.summableGtExp <;> assumption
  have : AnalyticAtIsLinearMapCondition := by apply PureShimura.GaloisActionOnPoints.Ab.evalDistinct_7 <;> assumption
  have : DifferentiableAnalyticOnNhdCondition := by apply PureShimura.GaloisActionOnPoints.Ab.vanishingIdealEqIdeal_2 <;> assumption
  have : ModelHeightCondition := by apply PureShimura.GaloisActionOnPoints.UnivMemAnalyticAtTheory.mvPolynomialEqEval_2 <;> assumption
  have : ToRCondition := by apply PureShimura.GaloisActionOnPoints.UnivMemAnalyticAtTheory.ofRealIdentity <;> assumption
  have : LamBijectiveCondition := by apply PureShimura.GaloisActionOnPoints.UnivMemAnalyticAtTheory.valuationIdentityLamIdentity <;> assumption
  have : IsAlgebraicSubringCondition_2 := by apply PureShimura.GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.epImpl <;> assumption
  have : OfRealCondition := by apply PureShimura.GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.epsilonMulVecMulVec <;> assumption
  have : CharZeroIsAlgClosedCondition := by apply PureShimura.GaloisActionOnPoints.TendstoImplicitFunctionOfProdTheory.aevalEqU <;> assumption
  have : IntermediateFieldAdjoinCondition := by apply PureShimura.GaloisActionOnPoints.FgIffSubgroupFgFgOfSurjectiveTheory.intermediateFieldEqTop_2 <;> assumption
  have : IsAlgebraicSubDepCondition := by apply PureShimura.GaloisActionOnPoints.CosAddSinAddTheory.torMulIdentity <;> assumption
  have : ContractibleSpaceIsPreconnected := by apply PureShimura.GaloisActionOnPoints.PosSemidefTraceSmulTheory.tailGtClosureMono <;> assumption
  have : SubmoduleContractibleSpaceCondition := by apply PureShimura.GaloisActionOnPoints.PosSemidefTraceSmulTheory.memOfSupersetInterMemNhdsWithin <;> assumption
  have : ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.AnalyticOnNhdMetricCondition := by apply PureShimura.GaloisActionOnPoints.ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.valuationLePow <;> assumption
  have : SubsemiringDepMatrixCondition_4 := by apply PureShimura.GaloisActionOnPoints.ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.specIdentity_2 <;> assumption
  have : ProConditionIdealCondition := by apply PureShimura.GaloisActionOnPoints.K.evalNeBall <;> assumption
  have : MatrixSubmoduleCondition_2 := by apply PureShimura.GaloisActionOnPoints.S.linearIndependentEqInl <;> assumption
  have : submoduleSubmodule_2 := by apply PureShimura.GaloisActionOnPoints.S.submoduleSubmodule_8 <;> assumption
  have : IntermediateFieldCountableCondition := by apply PureShimura.GaloisActionOnPoints.CoprimeSupportSupMatrixToEData.oneNeZeroUniv <;> assumption
  have : MvPolynomialSubringCondition_2 := by apply PureShimura.GaloisActionOnPoints.FderivFstSndSumTheory.starIdentity_3 <;> assumption
  have : FullCondition_2 := by apply PureShimura.GaloisActionOnPoints.S.subtypeEqIdeal <;> assumption
  have : ValuationSubringPolynomialCondition := by apply PureShimura.GaloisActionOnPoints.S.subringMembership <;> assumption
  have : MatrixIsNilpotentCondition := by apply PureShimura.GaloisActionOnPoints.Ab.subIdentityEval <;> assumption
  have : ProConditionSubmoduleCondition := by apply PureShimura.GaloisActionOnPoints.Ab.mapRingHomEqG <;> assumption
  have : ProConditionRelativeInequalityAt := by apply PureShimura.GaloisActionOnPoints.S.lam <;> assumption
  have : FilterIsOpenCondition := by apply PureShimura.GaloisActionOnPoints.AbsDistApproximatesDerivOnNhdsTheory.tendstoGt_28 <;> assumption
  have : NormedAddCommGroupNormedSpace_23 := by apply PureShimura.GaloisActionOnPoints.AbsDistApproximatesDerivOnNhdsTheory.algebraMapLeMul <;> assumption
  have : SubmoduleEvalCondition_2 := by apply PureShimura.GaloisActionOnPoints.OrzechPropertyInjectiveOfTheory.matrixOfId <;> assumption
  have : InjectiveSubringMonomialCondition := by apply PureShimura.GaloisActionOnPoints.EqLocusMemConsSelfTheory.canonicalHeights_13 <;> assumption
  have : FilterTendstoCondition := by apply PureShimura.GaloisActionOnPoints.EventuallyMemNhdsWithinIffEqOrNeTheory.arg <;> assumption
  have : BaseVarSubMembershipCondition := by apply PureShimura.GaloisActionOnPoints.NeBotOfLeNhdsWithinInterOfMemTheory.traceMemSpan <;> assumption
  have : ProConditionMatrixCondition := by apply PureShimura.GaloisActionOnPoints.NhdsWithinProdEqSinPosOfPosOfLeOneTheory.distIdentity_6 <;> assumption
  have : ProConditionIdealCondition_2 := by apply PureShimura.GaloisActionOnPoints.EventuallyEqOfMemInterSelfTheory.expBound_6 <;> assumption
  have : ProConditionCondition := by apply PureShimura.GaloisActionOnPoints.EventuallyEqOfMemInterSelfTheory.expBound_7 <;> assumption
  have : PtsTailGtCondition := by apply PureShimura.GaloisActionOnPoints.K.idealEqLog <;> assumption
  have : SubgroupRingAutCondition := by apply PureShimura.GaloisActionOnPoints.EqOfNhdsWithinFgIffTheory.subgroupFgIff <;> assumption
  have : AddSubgroupMatrixCondition := by apply PureShimura.GaloisActionOnPoints.ElimSwapMemIInfFiniteTheory.mulMembership <;> assumption
  have : IsAlgebraicCondition_4 := by apply PureShimura.GaloisActionOnPoints.EqOfNhdsWithinFgIffTheory.mulBoundCarrier <;> assumption
  have : PlaceMaxPrimeCondition := by apply PureShimura.GaloisActionOnPoints.subgroupInProof_12.ballContinuousAt <;> assumption
  have : SubgroupSubsemiringDepCondition := by apply PureShimura.GaloisActionOnPoints.subgroupInProof_12.hk2Impl <;> assumption
  have : lieInProof := by apply PureShimura.GaloisActionOnPoints.MapTraceIntCastEqIntCastIffDvdSubTheory.lieInProof_69 <;> assumption
  exact ⟨‹_›, by apply IsPreconnectedConnectedComponentInTheory.idealCondition_22 <;> assumption⟩

theorem appendGt (h : AnalyticAtIsLinearMapCondition ∧ IdealCondition_2) : RCondition ∧ Nonempty EvenAevalIdentityValuationData :=
  ⟨IsPreconnectedConnectedComponentInTheory.canonInProof h.1 h.2, ⟨⟨fun D => (IsPreconnectedConnectedComponentInTheory.canonInProof h.1 h.2 D).some⟩⟩⟩

end PureShimura.GaloisActionOnPoints
