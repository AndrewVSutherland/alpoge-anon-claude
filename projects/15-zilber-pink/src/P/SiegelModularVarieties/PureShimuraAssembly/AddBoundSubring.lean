import P.InvariantKernelsAndNorms.InvariantDistanceBounds.TendstoUniformlyOnHasSum
import P.PureShimuraVarieties.HermitianSymmetricDomains.Count
import P.InvariantKernelsAndNorms.WeightFiltrations.SubMembershipArithmeticAction

set_option autoImplicit false
namespace PureShimura.AutomorphicForms.P
variable (cn : BasisAevalIdentityCondition) (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (hc : Lie.PtsBijOnCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (lv : F.CanonicalHeightsImpl)
include cn ch auImpl hc addBound_2 lv
theorem submoduleInProof_199 : submoduleInProof_10 := submoduleSupport ⟨cn, ch, auImpl, hc, addBound_2, lv⟩
theorem addBoundSubring_2 : IntermediateFieldAdjoinCondition.CastGtAtTopCondition := atTopMemSubMembership_2 ⟨cn, ch, auImpl, hc, addBound_2, lv⟩
theorem addBoundSubring : AtTopDetCondition := addBoundContinuous_2 ⟨cn, ch, auImpl, hc, addBound_2, lv⟩
end PureShimura.AutomorphicForms.P
