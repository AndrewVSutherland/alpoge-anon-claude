import P.SiegelModularVarieties.AnalyticDiscs.SubmoduleSymInjectiveMatrix
import P.SiegelModularVarieties.AnalyticDiscs.Submodule
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.HaMem
import P.SiegelModularVarieties.AnalyticDiscs.PolynomialCondition
set_option autoImplicit false
namespace SiegelModularVarieties.GaloisOrbitLemmas

theorem coefficientNormSubmoduleSym (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (expLeNorm : SubmoduleFinrankCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (addBound_3 : LieSubmoduleCondition) (dimInProof_3 : LieSubmoduleSubmoduleCondition) (dimInProof_2 : LieValuationPrimesCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (mulVecLinArithmeticAction : SymplecticGroupSubDepCondition)
    (colLeSpan : ContainsSpecialLinearLieCondition_2) (u1 : SequenceOfBlowupsCondition.U1Impl) (j1Impl : SequenceOfBlowupsCondition.LamAlgebraicNumbersCondition) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (hValuationSubringGtPowerSeries : SequenceOfBlowupsCondition.IdealCondition) (sumBound : SequenceOfBlowupsCondition.MatrixIdealConditionCondition) (coreInProof_10 : SequenceOfBlowupsCondition.MvPolynomialIsConnectedCondition) (powBoundLeTrans : SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition_3)
    (analyticOnNhdInProof_2 : SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_5) (analyticOnNhdInProof_3 : SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_4) (k4 : SequenceOfBlowupsCondition.IntermediateFieldSubgroupEquiv) (mon : SequenceOfBlowupsCondition.SubmoduleCondition_7) (coreInProof_8 : SequenceOfBlowupsCondition.SubgroupLieSubalgebraCondition) : IdealMvPolynomialCondition_13 :=
  have h2 := ha2Impl j1Impl j2Impl hValuationSubringGtPowerSeries ha1Impl
  have e1 := valuationEqOne_5 l1 l2Impl
  have en := coefficientNormInProof_15 l1 l2Impl
  have c := subMemSubmodule j2Impl hValuationSubringGtPowerSeries boundConditionFlat h2 e1
  have d2 := InrInlCondition.submoduleSym l1 j2Impl hValuationSubringGtPowerSeries InrInlCondition.addIdentityMatrixIdentity
  have f := InrInlCondition.injectiveMatrix_14 j2Impl InrInlCondition.addIdentityMatrixIdentity d2 (InrInlCondition.sumBoundEquiv sumBound (InrInlCondition.mapMulMulKroneckerMul u1 hValuationSubringGtPowerSeries) k4)
    (InrInlCondition.monAddBound hValuationSubringGtPowerSeries mon coreInProof_8 addBound_3)
  have finsuppAntidiagIffDegree := pushEvalGt evalIsCoveringMapRestrictPreimage leDivIffMax
  have evalEqSuccAbove := submoduleInProof_182 j2Impl hValuationSubringGtPowerSeries powBoundLeTrans boundConditionFlat
    (hqMem hValuationSubringGtPowerSeries analyticOnNhdInProof_2 (rootMove coreInProof_10 hcardEvalGt analyticAtMvPolynomial finsuppAntidiagIffDegree) isPreconnectedOfForallPairEvalGt (hrankRank evalIsCoveringMapRestrictPreimage hcardEvalGt))
    (moveTwoMap j2Impl analyticOnNhdInProof_2 finsuppAntidiagIffDegree (leRflLeDivIffMap starRingEndMulConj) (intermediateFieldBoundCondition boundConditionFlat) (uniqLift j2Impl hValuationSubringGtPowerSeries keyInj (huBall analyticOnNhdInProof_3))) e1 c
    (prodEqOne j2Impl hValuationSubringGtPowerSeries e1 (ha3Impl h2 e1) aevalIdentity (mapsToIdentity h2 e1)) (colIdentity j2Impl hValuationSubringGtPowerSeries analyticOnNhdInProof_3 keyInj) (isOpenMemTarget j2Impl hValuationSubringGtPowerSeries h2 e1) ballInProof_7
    (sepResMap hcardEvalGt AddValuationCondition.totalDegreeEqAeval_2 OfAssociativeAlgebraOfAssociativeTheory.expLeTrans normIntCast) d2 f
  have s := finrankCard G.mulIdentityOneIdentity
  have t2 := G.leRflJSquared l1 G.mulIdentityOneIdentity
  have t3Impl := G.addBoundCard_2 l1 expLeNorm logLeMul addBound_3 G.mulIdentityOneIdentity t2
  have cg := G.idealIdentityCardMap idealIdentity_2 t2 t3Impl
  have traceEqZero := G.proveClosedDistanceConstraints_2 l1 l2Impl G.mulIdentityOneIdentity
  have maxLeTotalMem := posGramMap (aIdentity mvPolynomialAeval_4 vanishingIdealEqIdeal) cardPolynomialIdentity_2
  have e := G.haMem l1 l2Impl expLeNorm logLeMul dimInProof_3 dimInProof_2 dimInProof_5 mulVecLinArithmeticAction colLeSpan
  have n := AddValuationCondition.propGramCardMap j2Impl logLeMul dimInProof_5 en c t3Impl (diagonalEqZero h2 e1 c algebraMapIdentity_3) (AddValuationCondition.coefficientNormPolynomialCondition l1 en G.mulIdentityOneIdentity AddValuationCondition.polynomialCondition_6)
    (addBoundPowBoundMap addBound_3 dimInProof_5 h2 e1 (G.coefficientNormInProof_27 l1 expLeNorm logLeMul addBound_3 G.mulIdentityOneIdentity t2)) (AddValuationCondition.coefficientNormInProof_11 l1 l2Impl cardPolynomialIdentity_2 G.mulIdentityOneIdentity s traceEqZero)
  have m := matrixEqArithmeticAction_2 j2Impl hValuationSubringGtPowerSeries l2Impl mulVecLinArithmeticAction boundConditionFlat e1 c G.mulIdentityOneIdentity
  submoduleConditionWittVectorMap j2Impl d2 evalEqSuccAbove (G.genIdentityFinMap_2 l2Impl dimInProof_5 en G.mulIdentityOneIdentity s t3Impl maxLeTotalMem traceEqZero (G.coefficientNormInProof_20 l1 G.mulIdentityOneIdentity s t3Impl cg traceEqZero) e n m)
    (G.genIdentityFinMap l2Impl dimInProof_5 en G.mulIdentityOneIdentity s t3Impl maxLeTotalMem (G.coefficientNormInProof_34 l1 G.mulIdentityOneIdentity s t3Impl cg) e n m)
end SiegelModularVarieties.GaloisOrbitLemmas
