import P.PureShimuraVarieties.AdelicGaloisAction.CoePowerSeries
import P.PureShimuraVarieties.AdelicGaloisAction.SelCon
import P.PadicFrobeniusMethod.SenTheory.OverSpecDetIdentity
import P.PadicFrobeniusMethod.SenTheory.UResidue
import P.PureShimuraVarieties.AdelicGaloisAction.StatementEqProofType
import P.PureShimuraVarieties.AdelicGaloisAction.RepInr
import P.PureShimuraVarieties.AdelicGaloisAction.IsAdicCompleteQuotientKerEquivOfSurjective
import P.PureShimuraVarieties.AdelicGaloisAction.MatrixRootCondition
import P.PureShimuraVarieties.AdelicGaloisAction.TopLie
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.ValuationEqMinpoly

set_option autoImplicit false
namespace PureShimura.PadicPlaces.ForAllDataInProof

theorem cardLeOfAddLeRight (aut : SiegelModularVarieties.F.SubfieldCountableCondition) (fn : YUCondition) (evalEqSum : CoreConditionSpanInsertCondition) (m0 : AdelicGaloisAction.modelInProof_2) (univPiFinset : AdelicGaloisAction.ArithmeticActionSpanBoundCondition) (subMembership : Z.SubringSubCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition)
    (elimBound : PadicFrobenius.SubringCountableCondition) (tor : H.TorsionPointsIsOfFinAddOrder) (charPIsLocalRing_2 : SpecialPointFrobenius.FiniteDimensionalSubmoduleMatrix) (good : SpecialPointFrobenius.SubMembershipValuationCondition) (sep : SpecialPointFrobenius.PolynomialNatDegreeCondition) (subalgebraInProof_271 : SpecialPointFrobenius.DetMatrixCondition_2) (fin : SpecialPointFrobenius.MvPolynomialEvalCondition_4) (S : EvenAevalIdentityValuationData)
    (env : PadicFrobenius.TopSubgroupCondition S) (ord : SpecialPointFrobenius.BasisIntermediateFieldCondition S) : IsAlgClosedCharZeroCondition_7 S :=
  have matrixEqExp := M.repInr fn m0 (M.rep subMembership) (M.fromColsGt_2 evalEqSum) (M.oneDivPosOfNatDvdMulRight cn addBound_2)
  A.selCon PureShimura.SenOperators.overSpecDetIdentity tor charPIsLocalRing_2 good PureShimura.SenOperators.locOverSpec (U.adjoinEqIntermediateField elimBound) matrixEqExp S (G.selOrd univPiFinset sep subalgebraInProof_271 fin good S ord) env
    (idealMvPolynomial_6.isIntegralToSubring PadicFrobenius.EqLiftRingHomFactorPowTheory.valuationEqMinpoly aut fn good PureShimura.SenOperators.overSpecDetIdentity (U.adjoinEqIntermediateField elimBound) PureShimura.SenOperators.G.charZeroCharZeroOfInjectiveRingHom_2 U.uSInProof (PureShimura.SenOperators.G.padDom PadicFrobenius.EqLiftRingHomFactorPowTheory.valuationEqMinpoly) (M.rep subMembership)
      (M.fromColsGt_2 evalEqSum) (M.linearMapMulRight cn addBound_2) matrixEqExp S env)
theorem htlImpl (aut : SiegelModularVarieties.F.SubfieldCountableCondition) (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (matrixInProof_30 : SiegelModularVarieties.IntegralClosureBounds.PtsMatrixCondition) (fn : YUCondition) (evalEqSum : CoreConditionSpanInsertCondition) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (f3Impl : AdelicGaloisAction.hscalarImpl)
    (sp : AdelicGaloisAction.MvPolynomialSubgroupCondition) (m0 : AdelicGaloisAction.modelInProof_2) (k : AdelicGaloisAction.K) (prodEqZero : AdelicGaloisAction.RankMulVecLinCondition) (addBound_2 : AdelicGaloisAction.TorsionValuationSubringCondition) (pc : AdelicGaloisAction.submoduleInProof_14) (canonicalHeights_4 : AdelicGaloisAction.TypCondition) (grImpl : AdelicGaloisAction.PairSubalgebraCondition) (univPiFinset : AdelicGaloisAction.ArithmeticActionSpanBoundCondition)
    (subMembership : Z.SubringSubCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (ch : MonodromyFramework.BasisDifferentiableCondition) (tor : H.TorsionPointsIsOfFinAddOrder) (matrixMvPolynomial : ChevalleyGroups.MorGtSubringCondition) (hc : Lie.PtsBijOnCondition) (fullEqSingle : Lie.PtsCondition) (factorialBound : Top.NumberFieldFinrankCondition_2)
    (up : Top.LieFinrankCondition) (ext : Top.PtsMatrixCondition_2) (valuationIdentity_10 : BinaryPolynomialImpl.NumberFieldValuationSubringCondition) (elimBound : PadicFrobenius.SubringCountableCondition) (factorialBoundIdentity : MulFinTwoEtaFinTwoTheory.TopPrimeCondition) (charPIsLocalRing_2 : SpecialPointFrobenius.FiniteDimensionalSubmoduleMatrix) (good : SpecialPointFrobenius.SubMembershipValuationCondition) (sep : SpecialPointFrobenius.PolynomialNatDegreeCondition)
    (subalgebraInProof_271 : SpecialPointFrobenius.DetMatrixCondition_2) (fin : SpecialPointFrobenius.MvPolynomialEvalCondition_4) (ty : SpecialPointFrobenius.PrimeNatDegreeCondition_2) (S : EvenAevalIdentityValuationData) (env : PadicFrobenius.TopSubgroupCondition S) (ord : SpecialPointFrobenius.BasisIntermediateFieldCondition S) (analyticAtInProof : ToMonoidHomUnderTheory.PrimeTopCondition S) : MulFinTwoEtaFinTwoTheory.SubalgebraSubmoduleCondition S :=
  FlipClosedCondition.K.htlImpl hc fullEqSingle ext factorialBound up matrixMvPolynomial valuationIdentity_10 matrixInProof_30 sp univPiFinset evalEqSum factorialBoundIdentity charPIsLocalRing_2 fin good subalgebraInProof_271 ty (FlipClosedCondition.K.pderivGtCountableRange auImpl f3Impl addBound_3 dimInProof_2 sp m0 k prodEqZero addBound_2 pc canonicalHeights_4 grImpl univPiFinset fn) S analyticAtInProof
    (cardLeOfAddLeRight aut fn evalEqSum m0 univPiFinset subMembership cn ch elimBound tor charPIsLocalRing_2 good sep subalgebraInProof_271 fin S env ord)

end PureShimura.PadicPlaces.ForAllDataInProof
