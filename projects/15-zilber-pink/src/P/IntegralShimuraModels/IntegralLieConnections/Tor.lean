import P.IntegralShimuraModels.IntegralLieConnections.ExistsVecMulEqZeroIffBij
import P.IntegralShimuraModels.IntegralLieConnections.ComapIffValuation
import P.IntegralShimuraModels.IntegralLieConnections.MatSec
import P.PureShimuraBounds.SpreadingOutSubrings.CongrDerivMat
import P.PureShimuraBounds.SpreadingOutSubrings.RankLeMinpoly
import P.PureShimuraBounds.SpreadingOutSubrings.TermElimInProof8
import P.PureShimuraBounds.SpreadingOutSubrings.NRow
import P.IntegralShimuraModels.IntegralLieConnections.AlgebraMapFactoria
import P.IntegralShimuraModels.IntegralLieConnections.ToFunMapAdd
import P.IntegralShimuraModels.IntegralLieConnections.MvPolynomialAlgebraicNumbers
import P.IntegralShimuraModels.IntegralLieConnections.HaveIFlat
import P.IntegralShimuraModels.IntegralLieConnections.MvPolynomialAlgebraicNumbers2
import P.IntegralShimuraModels.IntegralLieConnections.Subring
import P.IntegralShimuraModels.IntegralLieConnections.HaveIExpChar
import P.IntegralShimuraModels.IntegralLieConnections.IsAlgClosedFiniteTypeCondition
import P.PureShimuraBounds.SpreadingOutSubrings.AlgebraicNumbers
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.ValueEqZero

set_option autoImplicit false
namespace PureShimura.IntegralLieConnections.CharZeroSubmoduleCondition

theorem factorialBoundCut (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (lieClosure : F.LieClosureCondition) (mkHu : F.CardMvPolynomialCondition) (wz : AdelicGaloisAction.MinpolyIdentityPderivDivisibility) : SubsemiringDepSubmoduleCondition :=
  matIdentity_5 (fun _ _ _ hm _ _ _ polynomialMvPolynomial_3 => co hm polynomialMvPolynomial_3 fullCondition_2 wz) fun _ _ _ hm => IsClosedDiagonalContinuousAtTheory.comapIffValuation_2 a2 lieClosure mkHu three_pos dvd_rfl hm
theorem tor : TorsionPointsIsOfFinAddOrder := subringInProof_243 P.existsLeftInvLie haveIFlat
theorem subInProof_38 (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (lieClosure : F.LieClosureCondition) (mkHu : F.CardMvPolynomialCondition) (wz : AdelicGaloisAction.MinpolyIdentityPderivDivisibility) (instNoIndexOfNat : AdelicGaloisAction.NumberFieldSubfieldCondition_2) (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (c2 : GaloisActionOnPoints.AnalyticAtIsLinearMapCondition)
    (el : GaloisActionOnPoints.IsAlgebraicSubDepCondition) (logLeNatAbs : ChevalleyGroups.ForAllDataIsLocalRingCondition_2) (r1 : ChevalleyGroups.MvPolynomialCardCondition) (r2 : ChevalleyGroups.NumberFieldFinrankCondition_2) (addBound : ChevalleyGroups.ForAllDataSubringCondition) (zMod_4 : ChevalleyGroups.SubfieldCountableCondition) (hboundaryEq : ChevalleyGroups.IdealValuationSubringCondition) (toSubmoduleInProof_2 : SubmonoidConditionCondition) : spanSubmoduleZMod :=
  have jt := P.supportMemIdeal ch auImpl P.aevalEqSpan
  have fr := P.existsIdealSpan ch auImpl jt
  P.finrankIdentityToSubmodule c2 instNoIndexOfNat P.int P.algebraMapIdentity_4 (algebraMapFactoria logLeNatAbs tor haveIExpChar) fullCondition_2 hxSucc finiteTypeInProof toSubmoduleInProof_2 (factorialBoundCut a2 lieClosure mkHu wz)
    (P.gen ch auImpl fullCondition_2 jt (P.totalDegreeEqAeval fullCondition_2 jt (P.analyticAtMatrix_2 P.chartAtEqFderiv jt el) (P.andSelfMemNhdsWithin ch auImpl lieClosure P.mNePolynomial)))
    (existsUnivIdentityConvLhs subringInProof_154 (PadicFrobenius.hInlGt.valueEqZero_146 r1 r2 addBound zMod_4 hboundaryEq)) fr (P.rankLeMinpoly a2 lieClosure fullCondition_2 P.algebraMapIdentity_4 jt mvPolynomialCastRingHom_3 fr) (P.injRingHom auImpl fullCondition_2 jt)

end PureShimura.IntegralLieConnections.CharZeroSubmoduleCondition
