import P.SiegelModularVarieties.TangentSpaceHeights.SMemEval2
import P.SiegelModularVarieties.TangentSpaceHeights.IdealQuotientXBound
import P.SiegelModularVarieties.TangentSpaceHeights.CastIdentity
import P.SiegelModularVarieties.TangentSpaceHeights.CongrDerivFlow
import P.SiegelModularVarieties.TangentSpaceHeights.IsRightUse
import P.SiegelModularVarieties.TangentSpaceHeights.FunSubHasDerivAt
import P.SiegelModularVarieties.TangentSpaceHeights.ImpMvPolynomial
import P.SiegelModularVarieties.TangentSpaceHeights.EvalEqZero
import P.SiegelModularVarieties.TangentSpaceHeights.SubringFactorialDvdFactorial
import P.SiegelModularVarieties.TangentSpaceHeights.TanWithReducible

set_option autoImplicit false
namespace MixedSiegelBounds.ThetaHeightBounds
open SiegelModularVarieties OptimalSubvarieties

theorem hbnImpl (l2Impl : TendstoFilterCondition) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (hValuationSubringGtPowerSeries : SequenceOfBlowupsCondition.IdealCondition) (c0 : SequenceOfBlowupsCondition.addSubgroupToAffine) (ci : SequenceOfBlowupsCondition.AnalyticAtInjectiveCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (sizeInProof : LieIntegralBoundCondition)
    (b1Impl : B1Impl) (submoduleInProof_8 : MBImpl) (h0 : ThetaGaloisOrbits.submoduleField) (good : SubringSubCondition_2) (go : InfinitePlaceValuationCondition 7) (cutExistsInjective : SubringMvPolynomialCondition_2) (matrixInProof_17 : H.MvPolynomialContainsSpecialLinear_2 (SiegelOptimalBounds.iteratedTower 20)) (polySubmoduleCompletion : H.SubringNumberFieldCondition_6)
    (inv : H.IdealValuationSubringCondition) : SubringConditionMvPolynomial_2 :=
  top h0 submoduleInProof_8 go H.subalgebraInProof_78 H.ackBoundSqrtBound H.matrixLogEqSum H.existsAddSubmonoid_2 (H.impMvPolynomial_2 sizeInProof) polySubmoduleCompletion inv (subringFactorialDvdFactorial l2Impl j2Impl withReducibleInProof_5 hValuationSubringGtPowerSeries ci prodEqMul maxLeMaxRightMap b1Impl submoduleInProof_8 good cutExistsInjective)
    (sMemEval matrixInProof_17 (SzProdZpowTheory.evalEqZero_19 (idealQuotientXBound c0 isAlgClosedAlgebraicClosure_2)) elimPairIdentity memFactorialBound (haveIAlgebraMap (tanPairIdentity IntegralClosureBounds.subgroupInProof_6.p3Impl isAlgClosedAlgebraicClosure_2)) uniformBoundsArtinLSeries subgroupInProof_5)

end MixedSiegelBounds.ThetaHeightBounds
