import P.PadicFrobeniusMethod.FrobeniusEigenvalues.VecMulVecMulZeroVecMul
import P.PureShimuraVarieties.AdelicGaloisAction.AlgebraMapEqSingle
import P.PureShimuraVarieties.AdelicGaloisAction.OfSupportFiniteCoe
import P.PureShimuraVarieties.AdelicGaloisAction.CanonicalHeights
import P.PureShimuraVarieties.AdelicGaloisAction.ZeroLocusIff
import P.PureShimuraVarieties.AdelicGaloisAction.ZModIdentity
import P.PureShimuraVarieties.AdelicGaloisAction.MulVecZeroLie

set_option autoImplicit false
namespace PureShimura.FlipClosedCondition.K

theorem htlImpl (hc : Lie.PtsBijOnCondition) (fullEqSingle : Lie.PtsCondition) (ext : PureShimura.Top.PtsMatrixCondition_2) (factorialBound : Top.NumberFieldFinrankCondition_2) (up : Top.LieFinrankCondition) (matrixMvPolynomial : ChevalleyGroups.MorGtSubringCondition) (valuationIdentity_10 : BinaryPolynomialImpl.NumberFieldValuationSubringCondition)
    (matrixInProof_30 : SiegelModularVarieties.IntegralClosureBounds.PtsMatrixCondition) (sp : AdelicGaloisAction.MvPolynomialSubgroupCondition) (univPiFinset : AdelicGaloisAction.ArithmeticActionSpanBoundCondition) (evalEqSum : CoreConditionSpanInsertCondition) (factorialBoundIdentity : MulFinTwoEtaFinTwoTheory.TopPrimeCondition) (charPIsLocalRing_2 : SpecialPointFrobenius.FiniteDimensionalSubmoduleMatrix) (fin : SpecialPointFrobenius.MvPolynomialEvalCondition_4) (valuationLtOne : SpecialPointFrobenius.SubMembershipValuationCondition)
    (auImpl : SpecialPointFrobenius.DetMatrixCondition_2) (ty : SpecialPointFrobenius.PrimeNatDegreeCondition_2) (pderivGt : ValuationPrimesSubgroupZModCondition) (S : EvenAevalIdentityValuationData) (prodEqZero : ToMonoidHomUnderTheory.PrimeTopCondition S) (h : PadicPlaces.IsAlgClosedCharZeroCondition_7 S) : MulFinTwoEtaFinTwoTheory.SubalgebraSubmoduleCondition S :=
  zeroLocusIff S (htjImpl sp univPiFinset evalEqSum factorialBoundIdentity (normedSpaceEqExp_2 hc) pderivGt (denseInProof_3 charPIsLocalRing_2 fin univPiFinset) (canonicalHeights_20 ext sp hc fullEqSingle Lie.matrixCondition_25 factorialBound up (normedSpaceEqExp_2 hc) ofSupportFiniteCoe_2
    (aevalIdentity valuationIdentity_10 (normedSpaceEqExp_2 hc) zModIdentity_9) LT.M.mulVecZeroLie) S (ht1Impl fin ty trdegCentre aevalNeElim (algebraMapIffIntegralClosure matrixInProof_30) (normedSpaceEqExp_2 hc) rep (fromColsGt_2 matrixMvPolynomial) idealInclusion (denseInProof_3 charPIsLocalRing_2 fin univPiFinset) S
      (canonicalHeights_5 univPiFinset auImpl fin valuationLtOne trdegCentre (fromColsGt_2 matrixMvPolynomial) S prodEqZero) h))

end PureShimura.FlipClosedCondition.K
