import P.IntegralShimuraModels.AutomorphicGradedModel.FoundationsLemmas
import P.IntegralShimuraModels.EtaleCompletions.PowEqSub
import P.IntegralShimuraModels.EtaleCompletions.BasicOpenSubsetUnramifiedLocusIffResidue
import P.IntegralShimuraModels.IntegralAffineCharts.LsmulAway
import P.IntegralShimuraModels.EtaleCompletions.EtaleLamMvPolynomial
import P.IntegralShimuraModels.IntegralAffineCharts.HasMapAway
import P.IntegralShimuraModels.IntegralAffineCharts.SubMembership
import P.IntegralShimuraModels.IntegralAffineCharts.IsUnitIffExistsSubEqIffEqAdd
import P.IntegralShimuraModels.IntegralAffineCharts.TransitionMap2
import P.IntegralShimuraModels.IntegralAffineCharts.ExistsMvPolynomialAeval
import P.IntegralShimuraModels.IntegralAffineCharts.LeSupLeftEqSymmApply
import P.IntegralShimuraModels.IntegralAffineCharts.PowBound
import P.IntegralShimuraModels.IntegralAffineCharts.RegSubMembership
import P.IntegralShimuraModels.IntegralAffineCharts.IsAlgebraicAlgHomIffLam
import P.IntegralShimuraModels.IntegralAffineCharts.LeInclusion
import P.IntegralShimuraModels.IntegralAffineCharts.PlaceInlInr
import P.IntegralShimuraModels.IntegralAffineCharts.Subring
import P.IntegralShimuraModels.IntegralAffineCharts.ElimBound
import P.IntegralShimuraModels.IntegralAffineCharts.OfNatCond
import P.IntegralShimuraModels.IntegralAffineCharts.SubringEtaleLamEtaleRegData
import P.IntegralShimuraModels.IntegralAffineCharts.BallContinuousAt
import P.IntegralShimuraModels.IntegralAffineCharts.TransitionMap
import P.IntegralShimuraModels.IntegralAffineCharts.CoeffIdentity
import P.IntegralShimuraModels.IntegralAffineCharts.NewFib
import P.IntegralShimuraModels.IntegralAffineCharts.CfSat
import P.IntegralShimuraModels.IntegralAffineCharts.DvdRflAlg
import P.IntegralShimuraModels.IntegralAffineCharts.DvdRflMk
import P.IntegralShimuraModels.IntegralAffineCharts.Subring2
import P.IntegralShimuraModels.IntegralAffineCharts.SatMulIff
import P.PureShimuraBounds.CongruenceSpans.RangeIdentity
import P.IntegralShimuraModels.IntegralAffineCharts.MatMultiset
import P.IntegralShimuraModels.IntegralAffineCharts.ArrIdentity
import P.IntegralShimuraModels.IntegralAffineCharts.Push2
import P.PureShimuraBounds.SpreadingOutSubrings.AckBound
import P.IntegralShimuraModels.IntegralAffineCharts.JacLie
import P.IntegralShimuraModels.IntegralLieConnections.MvPolynomialAlgebraicNumbers

set_option autoImplicit false
namespace PureShimura.IntegralAffineCharts

theorem aevalIdentityPush (fn : YUCondition) (tendstoGtAtTop_2 : AdelicGaloisAction.ExpSymSubgroupCondition) (idealEqLog : H.PtsTailGtCondition) (polynomialMvPolynomial : AutomorphicModel.DimRangeCondition) (vb : IntegralLieConnections.spanSubmoduleZMod) (ex : LieSubmoduleSubmoduleCondition_2.ValuationSubringPrimeCondition_2) (inj : IntegralExpansions.ValuationSubringAevalCondition) (submoduleFiniteDimensional : MBImpl.AlgSubfieldCondition)
    (powDvdIdeal : MBImpl.ForAllDataIsLocalRingCondition) (star : MBImpl.CharZeroIsAlgClosedCondition_4) (colIdentity : MBImpl.AlgRationalPointCondition) (finiteTypeEqSpec : MBImpl.ExistsSingleSubringCondition) (normedFieldEqNorm : IntegralExpansions.cardOnePoint) (colIdentityIntegrableGt : HeckeFrobenius.CoprimeSubalgebraConditionCondition_2) (traceEqZero : HeckeFrobenius.SubringExistsSingleCondition) (pderivGt : HeckeFrobenius.matrixInProof_72)
    (etaleLamSubringIdentity : AutomorphicModel.ValuationRationalPointCondition) (S : EvenAevalIdentityValuationData) (all : matrixInProof_3.PrimeValuationSubringCondition_2 S) : MulSemiringActionCarrier.MvPolynomialSubgroupCondition_3 S := by
  have := R.aevalEqPolynomial; have := R.mvPolynomialEval_4; have := R.algebraizeAlgebraMap; have := R.tendstoGtCompletion; have := R.aevalIdentity_5; have := R.push; have := R.linearIndependentIdentity; have := R.residueEqZero_2
  have := R.evalEqFderiv; have := R.submoduleSystem_5; have := R.powEqSub_2; have := R.lieInProof_23 ex; have := ProjectiveVarietiesCondition_5.mulEqSubring; have := ElemIsNoetherianIffOfBijectiveTheory.etaleLamSingleMembership; have := ExistsLtFinrankOfInfiniteTheory.etaleLamMvPolynomial; have := ExistsIsStandardEtaleIsEtaleAtTheory.instMaxInProof
  have := IntegralLieConnections.P.mulEqPosDef; have := IntegralLieConnections.P.nonsingInvMulCancelRightIsUnitIff; have := IntegralLieConnections.P.int; have := hkbImpl; have finsuppAntidiagIffDegree := matrixEqExp fn; have := mvPolynomialEqAeval
  have : SubringSubCondition := subMembership (valuationBound_5 ‹_› ‹_›) ‹_› ‹_›
  have : IsOfFinAddOrderLinearIndependent := by apply NumberFieldValuationCondition_3.idealMemAdjoin; assumption
  have : SubmoduleMatrixSubringCondition := by apply NumberFieldValuationCondition_3.commuteIff <;> assumption
  have : SubringValuationSubringCondition := by apply hMap_16.powBoundInProof_141 <;> assumption
  have : SubringSubMembershipCondition := by apply submoduleZMod_5.regSubMembership <;> assumption
  have : StdHomogeneousCondition := by apply submoduleZMod_5.primeCoprimeIffNotDvd <;> assumption
  have : IdealMvPolynomialCondition_3 := by apply submoduleZMod_5.ringHomBound <;> assumption
  have : SubringCoprimeCondition := by apply submoduleZMod_5.placeInlInr <;> assumption
  have : EtaleCoordinatesToRingHomCondition := by apply B2Impl.isAdicCompleteInProof <;> assumption
  have : EtaleCoordinatesOverCondition := by apply B2Impl.elimBound_3 <;> assumption
  have : IsAlgClosedIntermediateField := by apply B2Impl.inrBound <;> assumption
  exact evalEqZero_3 S (aLeCard.rangeIdentity_3 submoduleFiniteDimensional powDvdIdeal star colIdentity finiteTypeEqSpec normedFieldEqNorm colIdentityIntegrableGt traceEqZero pderivGt (existsMvPolynomialAeval tendstoGtAtTop_2) logLeSubmodule.sumMemMap logLeSubmodule.hasDerivAtGtAeval (arrIdentity logLeSubmodule.hasDerivAtGtAeval finsuppAntidiagIffDegree idealEqLog polynomialMvPolynomial) logLeSubmodule.mulLeAck (IntegralLieConnections.BallDifferentiableOnCondition.ackBound_2 vb IntegralLieConnections.finiteTypeInProof) etaleLamSubringIdentity S all)
    (by apply NumberFieldValuationCondition_3.ballContinuousAt <;> assumption) (by apply addSubgroupToAffine.coeffEqConstantCoeff <;> assumption) (by apply addSubgroupToAffine.coeffIdentity_3 <;> assumption) (by apply addSubgroupToAffine.c3Impl <;> assumption)
    (by apply ToIsHausdorffIsRegularTheory.ofNatCond <;> assumption) (by apply B2Impl.ofNatCond_2 <;> assumption) (by apply hMap_16.dvdRflAlg <;> assumption) (by apply addSubgroupToAffine.dvdRflMk <;> assumption)
    (by apply hMap_20.htFinrankBound <;> assumption) (by apply ToIsHausdorffIsRegularTheory.mkHu <;> assumption) inj

end PureShimura.IntegralAffineCharts
