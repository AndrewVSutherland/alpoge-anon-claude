import P.SiegelModularVarieties.AnalyticDiscs.SubmoduleSymInjectiveMatrix
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.HaMem
import P.SiegelSubdomainBounds.MumfordTateBounds.CardFactorialCoefficientNorm
import P.MumfordTateHeights.ThetaFunctions.LamIdentity
import P.SiegelSubdomainBounds.MumfordTateBounds.ExistsIsPrimitiveRootPowEqOneIffDvd
import P.SiegelModularVarieties.ProductLieSubalgebras.EvalEqZero
import P.SiegelThetaBounds.ThetaNullValues.Shift
import P.SiegelModularVarieties.ProductLieSubalgebras.GramCard2
import P.SiegelModularVarieties.AnalyticDiscs.FactorialBoundSubmatrixIdentity
import P.SiegelModularVarieties.AnalyticDiscs.Submodule2
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.GaloisOrbitLemmas
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof)
open MvPolynomial (eval)

theorem gramCardAIdentity : ContainsSpecialLinearCardCondition_22 := gramCard_4 (aIdentity mvPolynomialAeval_4 vanishingIdealEqIdeal) cardPolynomialIdentity_2

theorem coefficientNormInProof_32 (F : G.frameInProof) (expLeNorm : SubmoduleFinrankCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (addBound_3 : LieSubmoduleCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (u1 : SequenceOfBlowupsCondition.U1Impl) (j1Impl : SequenceOfBlowupsCondition.LamAlgebraicNumbersCondition) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition)
    (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (hValuationSubringGtPowerSeries : SequenceOfBlowupsCondition.IdealCondition) (sumBound : SequenceOfBlowupsCondition.MatrixIdealConditionCondition) (coreInProof_10 : SequenceOfBlowupsCondition.MvPolynomialIsConnectedCondition) (powBoundLeTrans : SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition_3) (analyticOnNhdInProof_2 : SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_5) (analyticOnNhdInProof_3 : SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_4) (k4 : SequenceOfBlowupsCondition.IntermediateFieldSubgroupEquiv)
    (mon : SequenceOfBlowupsCondition.SubmoduleCondition_7) (coreInProof_8 : SequenceOfBlowupsCondition.SubgroupLieSubalgebraCondition) (pairIdentity : ThetaFunctions.subfieldInProof_4) (lieInProof_5 : IsSymmSubDepCondition) (withReducibleInProof_7 : MvPolynomialSubgroupCondition_26) (red : ContainsSpecialLinearArithmetic) (cardFactorial_4 : ContainsSpecialLinearCardCondition_32) (ms : ContainsSpecialLinearLieCondition_8) : ContainsSpecialLinearCardCondition_18 :=
  have l1 := F.l1
  have l2Impl := F.l2Impl
  have h2 := ha2Impl j1Impl j2Impl hValuationSubringGtPowerSeries ha1Impl
  have e1 := valuationEqOne_5 l1 l2Impl
  have en := coefficientNormInProof_15 l1 l2Impl
  have c := subMemSubmodule j2Impl hValuationSubringGtPowerSeries boundConditionFlat h2 e1
  have finsuppAntidiagIffDegree := pushEvalGt evalIsCoveringMapRestrictPreimage leDivIffMax
  have b := N.linSubmodule l1 l2Impl j2Impl F.prodEqMul F.maxLeMaxRightMap
  have a := ExpLieCondition.subIff_2 l2Impl F.prodEqMul F.maxLeMaxRightMap F.modelInProof F.modelInProof_3 lieInProof_5
  have logLeFinrank := submonoidInProof_9.cardProdCard cardFactorial_4
  have closedBallMembership := G.subSubmodule F
  have t1 := SiegelModularVarieties.GaloisOrbitLemmas.G.mulIdentityOneIdentity
  OptimalSubvarieties.ThetaGaloisOrbits.submoduleInProof_182 en l1 l2Impl addBound_3 j2Impl hValuationSubringGtPowerSeries withReducibleInProof_5 (SiegelModularVarieties.InrInlCondition.submoduleSym l1 j2Impl hValuationSubringGtPowerSeries SiegelModularVarieties.InrInlCondition.addIdentityMatrixIdentity) sumBound (SiegelModularVarieties.InrInlCondition.mapMulMulKroneckerMul u1 hValuationSubringGtPowerSeries) k4 mon coreInProof_8
    e1 c (prodEqOne j2Impl hValuationSubringGtPowerSeries e1 (ha3Impl h2 e1) aevalIdentity (SiegelModularVarieties.GaloisOrbitLemmas.mapsToIdentity h2 e1)) F.prodEqMul F.maxLeMaxRightMap F.modelInProof F.hCardBound_3
    (shortUniq_2 withReducibleInProof_5 powBoundLeTrans analyticOnNhdInProof_2 analyticOnNhdInProof_3 keyInj (huBall analyticOnNhdInProof_3) finsuppAntidiagIffDegree (leRflLeDivIffMap starRingEndMulConj) (intermediateFieldBoundCondition boundConditionFlat)
      (rootMove coreInProof_10 hcardEvalGt analyticAtMvPolynomial finsuppAntidiagIffDegree) isPreconnectedOfForallPairEvalGt (hrankRank evalIsCoveringMapRestrictPreimage hcardEvalGt) h2 e1 c ballInProof_7
      (sepResMap hcardEvalGt AddValuationCondition.totalDegreeEqAeval_2 OfAssociativeAlgebraOfAssociativeTheory.expLeTrans normIntCast)) withReducibleInProof_7
    (ExpLieCondition.factorialBoundSubmatrixIdentity en l2Impl j2Impl hValuationSubringGtPowerSeries e1 c (diagonalEqZero h2 e1 c algebraMapIdentity_3) F.prodEqMul F.maxLeMaxRightMap F.modelInProof F.modelInProof_3 closedBallMembership b (castRingHomMapMatrix l1 l2Impl pairIdentity) a
      (ExpLieCondition.onePosFactorialBound j2Impl logLeMul addBound_3 dimInProof_5 (MumfordTateBounds.leRfl_6 addBound_3 coefficientNormSubmodule) (SiegelModularVarieties.GaloisOrbitLemmas.G.coefficientNormInProof_27 l1 expLeNorm logLeMul addBound_3 t1 (SiegelModularVarieties.GaloisOrbitLemmas.G.leRflJSquared l1 t1))
        (AddValuationCondition.coefficientNormPolynomialCondition l1 en t1 AddValuationCondition.polynomialCondition_6) (AddValuationCondition.coefficientNormInProof_11 l1 l2Impl cardPolynomialIdentity_2 t1 (finrankCard t1) (SiegelModularVarieties.GaloisOrbitLemmas.G.proveClosedDistanceConstraints_2 l1 l2Impl t1)))
      (ExpLieCondition.factorialBoundCardSum l1 l2Impl F.prodEqMul F.maxLeMaxRightMap a logLeFinrank (factorialBoundCardProd l1 ThetaFunctions.cardRepeat))
      (ExpLieCondition.redFactorialBound red j2Impl hValuationSubringGtPowerSeries h2 e1 F.prodEqMul F.maxLeMaxRightMap F.sizeInProof F.modelInProof_3 lieInProof_5 ms closedBallMembership b (N.factorialBoundSubmatrixIdentity_2 l1 l2Impl cardFactorial_3 F.prodEqMul F.maxLeMaxRightMap) (submonoidInProof_9.subringMulIdentity F.m1 F.prodEqMul) logLeFinrank)
      (ExpLieCondition.lamPowBound l2Impl F.prodEqMul F.sizeInProof F.modelInProof_3 closedBallMembership))

theorem impInProof_6 (h : ContainsSpecialLinearCardCondition_15) : ContainsSpecialLinearCardCondition_32 := fun κ _ R a b => (h κ R a b).imp fun _ x => ⟨SiegelOptimalBounds.up x.1, x.2⟩
theorem ofFiniteCastNonneg (h : ContainsSpecialLinearLieCondition_4) : ContainsSpecialLinearLieCondition_8 := fun g r c h0 R a b d e => (h g r c h0 R a b d e).imp fun _ x => ⟨SiegelOptimalBounds.up x.1, x.2⟩

end OptimalSubvarieties.ThetaGaloisOrbits
