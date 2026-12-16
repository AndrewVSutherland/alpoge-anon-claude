import P.SiegelModularVarieties.TangentSpaceHeights.TraceEqMul
import P.SiegelModularVarieties.AnalyticZeroLoci.SummableSubMembershipCondition
import P.SiegelModularVarieties.AnalyticZeroLoci.IdealSpan
import P.SiegelModularVarieties.AnalyticZeroLoci.BijBall
import P.PureShimuraVarieties.SiegelSets.SysFin
import P.SiegelModularVarieties.AnalyticZeroLoci.ValuationBound
import P.SiegelModularVarieties.AnalyticZeroLoci.MulCommLinearMap
import P.SiegelModularVarieties.AnalyticZeroLoci.AwayZeroLocus
import P.SiegelModularVarieties.AnalyticZeroLoci.DepModel
import P.SiegelModularVarieties.AnalyticZeroLoci.Loc
import P.SiegelModularVarieties.AnalyticZeroLoci.Mid
import P.SiegelModularVarieties.AnalyticZeroLoci.FinInf
import P.SiegelModularVarieties.AnalyticZeroLoci.ToRingHomAlgebraMap
import P.SiegelModularVarieties.AnalyticZeroLoci.Row
import P.SiegelModularVarieties.AnalyticZeroLoci.CardEqNatDegree
import P.PureShimuraVarieties.DerivativeEstimates.LinearIndependentEqInl
import P.SiegelModularVarieties.AnalyticZeroLoci.FreeAlgebraLePow
import P.SiegelModularVarieties.AnalyticZeroLoci.FunCompBij2
import P.SiegelModularVarieties.AnalyticZeroLoci.ExistsMvPolynomialTotalDegree
import P.SiegelModularVarieties.AnalyticZeroLoci.IteratedFDerivLinearIndepOnRangeIff

set_option autoImplicit false
namespace PureShimura.Z.ForAllDataInProof
variable (cn : AutomorphicForms.BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (matrixInProof_30 : AutomorphicForms.IsCompactIsOpenCondition)
include cn addBound_2 matrixInProof_30

theorem low : SubringSubCondition_3 := idealMvPolynomial_2.low matrixInProof_30 MapAddLeftNhdsZeroDegreeLeOfDvdTheory.analyticAtAnalyticAtConst_3 addBound_2 L.comapIdentityConnectedComponentIn cn
theorem sysFullLow : H.BaseExpCondition := idealMvPolynomial_2.sysFull (low cn addBound_2 matrixInProof_30) (submonoidCondition.linearIndependentEqInl cn)
theorem mvPolynomialEqZero (redMemPts : H.SubMembershipArithmeticAction_2) : H.TotalDegreeIdealCondition := submonoidCondition.sysFin L.canonicalHeights redMemPts (submonoidCondition.linearIndependentEqInl cn) (sysFullLow cn addBound_2 matrixInProof_30)
theorem logHeightLeFinrank_2 (redMemPts : H.SubMembershipArithmeticAction_2) (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (analyticAtLeTrans : MonodromyFramework.SubringMatrixCondition) (subringInProof_501 : AutomorphicForms.SubalgebraCastGtCondition) (analyticAtEqFderivGt : G.MinpolyIdentityFderivGtCondition) (metricBall : G.MetricBallCondition_2) (axImpl : SequenceOfBlowupsCondition) (hk : AdelicGaloisAction.YPairCondition) (pc : AdelicGaloisAction.submoduleInProof_14)
    (tanInProof : OptimalSubvarieties.ThetaGaloisOrbits.SubfieldDerivationCondition) (h0 : OptimalSubvarieties.ThetaGaloisOrbits.submoduleField) (lim : OptimalSubvarieties.SubringCharZeroCondition_2) (differentiableAtGtFderiv : OptimalSubvarieties.UniformizingMaps.IsOpenDifferentiableOnCondition_2) (p1 : SiegelModularVarieties.F.colIdentityMemValuationSubring) (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (t1 : SiegelModularVarieties.ElimPolynomialCondition)
    (ci : SiegelModularVarieties.SequenceOfBlowupsCondition.AnalyticAtInjectiveCondition) (dq : SiegelModularVarieties.GaloisOrbitLemmas.SubfieldCountableCondition_3) (hasDerivAtEqEta : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldPrimeCondition) (valuationBound_5 : SiegelModularVarieties.GaloisOrbitLemmas.IntermediateFieldIsAlgClosed) (f1 : ThetaFunctions.hcoordEach) (f3Impl : ThetaFunctions.hscalarImpl) (S : EvenAevalIdentityValuationData) : H.NumberFieldSubalgebraCondition S :=
  have subMembership := subringInProof.subMembership cn addBound_2 auImpl A.algebraicNumbersRange (subringInProof.overSpec hk pc)
  TotalDegreeCondition.idealSpan_18 lim h0 dq f3Impl (IsPrimeMvPolynomialCondition.secLim tanInProof OptimalSubvarieties.ThetaGaloisOrbits.K.detIdentityTendsto h0 p1 A.freeAlgebraLePow A.analyticAtConstOfForall A.conclusionInProof_2 A.valuationBound_5)
    (valuationSubringInProof.impSymInjInd arithmeticInProof_3.impSym arithmeticInProof_3.injInd A.freeAlgebraLePow addBound_2 minpolyIdentity cn subringInProof_501 L.canonicalHeights differentiableAtGtFderiv (submonoidCondition.finInf cn addBound_2) submonoidCondition.mulCommLinearMap (arithmeticInProof_3.trdegEqCardinal cn submonoidCondition.mid submonoidCondition.mulCommLinearMap)
      (idealMvPolynomial_2.intermediateFieldSingleMembership (sysFullLow cn addBound_2 matrixInProof_30) cn) (arithmeticInProof_3.jt (mvPolynomialEqZero cn addBound_2 matrixInProof_30 redMemPts) (idealMvPolynomial_2.minpolyIdentitySingleMembership (low cn addBound_2 matrixInProof_30) (sysFullLow cn addBound_2 matrixInProof_30) submonoidCondition.mulCommLinearMap analyticAtLeTrans minpolyIdentity cn))
      (subringInProof.mvPolynomialEqT minpolyIdentity ci) (DiffEqEmptyMemOfFrequentlyOfTheory.bijAnalyticAtPiIff t1 L.continuousContinuous L.comapIdentityConnectedComponentIn analyticAtEqFderivGt metricBall axImpl) subringInProof.conclusionInProof subMembership)
    subMembership (subringInProof.existsMvPolynomialTotalDegree f1 hasDerivAtEqEta valuationBound_5 A.toRingHomAlgebraMap (subringInProof.overSpec hk pc) (subringInProof.adjoinIffSubmodule cn addBound_2 A.den A.instValuationSubringMax)) S

end PureShimura.Z.ForAllDataInProof
