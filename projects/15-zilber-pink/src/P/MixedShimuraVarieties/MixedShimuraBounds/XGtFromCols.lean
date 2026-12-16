import P.SiegelModularVarieties.AnalyticZeroLoci.DenFin

set_option autoImplicit false
namespace PureShimuraBounds.Z.ForAllDataInProof
open PureShimura PureShimura.Z
variable (o : CramerGeneratesSolutionsGlobalData)
include o
theorem subMembership : SubringSubCondition := subringInProof.subMembership o.cn o.addBound_2 o.a2 PureShimura.Z.A.algebraicNumbersRange (subringInProof.overSpec o.hk o.pc)
theorem derivationEqTop : AlgebraicNumbersIsAlgebraicCondition := OptMemAlgebraicClosureIffTheory.ptsMatrixSupport o.auImpl
theorem aevalEqSpan : ProofCondition := OptMemAlgebraicClosureIffTheory.aevalEqSpan o.p1 o.p2
theorem subringAddBound : IndepCondition_2 := EraseLeadNatDegreeLeAuxEraseLeadTheory.subringAddBound o.p1 o.p2 o.p3Impl
theorem mulEqPow_2 : SubalgebraEndCondition_2 := EraseLeadNatDegreeLeAuxEraseLeadTheory.mulEqPow_2 o.p1 o.p2 o.p3Impl (aevalEqSpan o)
theorem logHeightBound : IsAlgClosedMvPolynomialCondition := hMap_28.logHeightBound o.a2 o.p1 o.p2
theorem etaleEqPow : SubMembershipNotInPrimeCondition := AndMaxSizeTheory.etaleEqPow (subringInProof.adjoinIffSubmodule o.cn o.addBound_2 PureShimura.Z.A.den PureShimura.Z.A.instValuationSubringMax)
theorem valuationBoundImage : IdealIdentityAlgebraicNumbers := have i := PureShimuraBounds.K.IsComplToBilinCondition.colLeSpan K.ForAllDataInProof.wIdentity_2 K.ForAllDataInProof.detIdentity_2 K.ForAllDataInProof.algebraicIndependentAlgebraic_2 K.ForAllDataInProof.intermediateFieldInProof_11 K.ForAllDataInProof.intermediateFieldInProof_10
  have y := hMap_28.factorialBoundPre i o.f1 o.a2 o.p1 o.p3Impl
  MulDivRightCommIsAlgClosedTheory.conclusionInProof_5 o.h0 o.f1 o.p1 o.p3Impl o.matrixInProof_17 MaxSizeSynthInstanceTheory.subIff_4 (subringAddBound o) (aevalEqSpan o) (hMap_29.preAlgebraicNumbers o.auImpl o.a2 o.f1 o.p1)
    (LtAckRightIdLeIterateOfIdLeTheory.uniformPoints_26 o.f1 (TransLeTransEqTheory.pIdentityContainsSpecialLinear y i K.ForAllDataInProof.wIdentity_2 K.ForAllDataInProof.intermediateFieldInProof_11) y) hMap_28.mulIdentityNatAbs (hMap_28.mvPolynomialEqRange o.p1 o.p3Impl)
theorem xGtFromCols : AlgebraicNumbersCondition_4 := valuationSubringInProof.xGtFromCols o.minpolyIdentity o.cn (idealMvPolynomial_2.intermediateFieldSingleMembership (PureShimura.Z.ForAllDataInProof.sysFullLow o.cn o.addBound_2 o.matrixInProof_30) o.cn) (subringInProof.mvPolynomialEqT o.minpolyIdentity o.ci)
  (DiffEqEmptyMemOfFrequentlyOfTheory.bijAnalyticAtPiIff o.t1 L.continuousContinuous L.comapIdentityConnectedComponentIn o.analyticAtEqFderivGt o.metricBall o.axImpl) (subMembership o) NormSqAddHasSumReTheory.pow NormSqAddHasSumReTheory.impInProof_4 NormSqAddHasSumReTheory.impInProof_2 (EvalMvPolynomialBijTheory.submoduleSubmoduleMove o.cn) MaxStepsAnalyticAtPiIffTheory.anaCondition
end PureShimuraBounds.Z.ForAllDataInProof
