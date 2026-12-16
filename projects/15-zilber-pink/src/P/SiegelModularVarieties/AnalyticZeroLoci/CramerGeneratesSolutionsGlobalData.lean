import P.SiegelModularVarieties.AnalyticZeroLoci.LogHeightLeFinrank
import P.SiegelModularVarieties.AnalyticZeroLoci.RelativeInequalityAt
import P.SiegelModularVarieties.AnalyticZeroLoci.Imp
import P.SiegelModularVarieties.AnalyticZeroLoci.PiFinsetCardCons
import P.SiegelModularVarieties.AnalyticZeroLoci.Shift
import P.SiegelModularVarieties.AnalyticZeroLoci.Shift2
import P.SiegelModularVarieties.AnalyticZeroLoci.LogDiscrBound
import P.SiegelModularVarieties.AnalyticZeroLoci.AnaCondition
import P.SiegelModularVarieties.AnalyticZeroLoci.FunCompBij
import P.SiegelModularVarieties.AnalyticZeroLoci.PtsMatrixSupport
import P.SiegelModularVarieties.AnalyticZeroLoci.EraseLeadCoeffOptionEquivLeft
import P.SiegelModularVarieties.AnalyticZeroLoci.ConePropext
import P.SiegelModularVarieties.AnalyticZeroLoci.PreAlgebraicNumbers
import P.SiegelModularVarieties.AnalyticZeroLoci.Low

set_option autoImplicit false
namespace PureShimuraBounds.Z.ForAllDataInProof
open PureShimura PureShimura.Z
structure CramerGeneratesSolutionsGlobalData : Prop where
  (cn : AutomorphicForms.BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (matrixInProof_30 : AutomorphicForms.IsCompactIsOpenCondition) (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (analyticAtEqFderivGt : G.MinpolyIdentityFderivGtCondition) (metricBall : G.MetricBallCondition_2) (axImpl : SequenceOfBlowupsCondition) (hk : AdelicGaloisAction.YPairCondition) (pc : AdelicGaloisAction.submoduleInProof_14)
  (h0 : OptimalSubvarieties.ThetaGaloisOrbits.submoduleField) (f1 : SiegelModularVarieties.F.colIdentityMemValuationSubring) (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition) (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (t1 : SiegelModularVarieties.ElimPolynomialCondition) (ci : SiegelModularVarieties.SequenceOfBlowupsCondition.AnalyticAtInjectiveCondition) (hasDerivAtEqEta : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldPrimeCondition)
  (g1 : ThetaFunctions.hcoordEach) (continuousLinearMapInProof : ThetaFunctions.hscalarImpl) (p1 : SiegelModularVarieties.IntegralClosureBounds.colIdentityMemValuationSubring) (p2 : SiegelModularVarieties.IntegralClosureBounds.BinaryPolynomialImpl) (p3Impl : SiegelModularVarieties.IntegralClosureBounds.subIff) (matrixInProof_17 : MixedSiegelBounds.H.MvPolynomialContainsSpecialLinear_2 (SiegelOptimalBounds.iteratedTower 20))
theorem valuationLePow_7 (o : CramerGeneratesSolutionsGlobalData) (colLeSpan : K.ContainsSpecialLinearCardCondition) (pIdentityContainsSpecialLinear : AlgebraicNumbersIdealCondition → TotalDegreeSubringCondition) (sumLeMul : SubMembershipSubalgebraCondition) (lv : SubringContainsSpecialLinear_5) (fr : SubMembershipNotInPrimeCondition) : NumberFieldSubalgebraCondition :=
  have subMembership := subringInProof.subMembership o.cn o.addBound_2 o.a2 PureShimura.Z.A.algebraicNumbersRange (subringInProof.overSpec o.hk o.pc)
  have sp := OptMemAlgebraicClosureIffTheory.aevalEqSpan o.p1 o.p2
  have eq := EraseLeadNatDegreeLeAuxEraseLeadTheory.subringAddBound o.p1 o.p2 o.p3Impl
  have eisensteinSeriesUpperHalfPlane := hMap_28.factorialBoundPre colLeSpan o.f1 o.a2 o.p1 o.p3Impl
  PureShimuraBounds.Z.logHeightLeFinrank_2 subMembership o.h0 o.continuousLinearMapInProof (OptMemAlgebraicClosureIffTheory.ptsMatrixSupport o.auImpl) eq sp (EraseLeadNatDegreeLeAuxEraseLeadTheory.mulEqPow_2 o.p1 o.p2 o.p3Impl sp) (hMap_28.logHeightBound o.a2 o.p1 o.p2)
    (sumLeMul o.matrixInProof_17 MaxSizeSynthInstanceTheory.subIff_4 eq sp (hMap_29.preAlgebraicNumbers o.auImpl o.a2 o.f1 o.p1) (LtAckRightIdLeIterateOfIdLeTheory.uniformPoints_26 o.f1 (pIdentityContainsSpecialLinear eisensteinSeriesUpperHalfPlane) eisensteinSeriesUpperHalfPlane) hMap_28.mulIdentityNatAbs (hMap_28.mvPolynomialEqRange o.p1 o.p3Impl))
    (valuationSubringInProof.xGtFromCols o.minpolyIdentity o.cn (idealMvPolynomial_2.intermediateFieldSingleMembership (PureShimura.Z.ForAllDataInProof.sysFullLow o.cn o.addBound_2 o.matrixInProof_30) o.cn) (subringInProof.mvPolynomialEqT o.minpolyIdentity o.ci) (DiffEqEmptyMemOfFrequentlyOfTheory.bijAnalyticAtPiIff o.t1 L.continuousContinuous L.comapIdentityConnectedComponentIn o.analyticAtEqFderivGt o.metricBall o.axImpl)
      subMembership NormSqAddHasSumReTheory.pow NormSqAddHasSumReTheory.impInProof_4 NormSqAddHasSumReTheory.impInProof_2 (EvalMvPolynomialBijTheory.submoduleSubmoduleMove o.cn) MaxStepsAnalyticAtPiIffTheory.anaCondition) lv (subringInProof.logDiscrBound o.g1 o.hasDerivAtEqEta PureShimura.Z.A.toRingHomAlgebraMap (subringInProof.overSpec o.hk o.pc) K.ForAllDataInProof.detIdentity_2 fr)
end PureShimuraBounds.Z.ForAllDataInProof
