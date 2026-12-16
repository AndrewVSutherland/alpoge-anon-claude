import P.MixedShimuraVarieties.JacobiForms.SubringFderivGt
import P.SiegelModularVarieties.SiegelSpaceAction.SubringMap
import P.MixedShimuraVarieties.ThetaFormComparison.Den

set_option autoImplicit false
namespace MixedShimura.Sc
theorem subringFderivGtMap (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (d : SubMembershipIsFormCondition) (t : BaseVarSubMembershipCondition) (lc : IsCompactSubgroupCondition) (fderivGt : InfinitePlaceModelCondition) (al : MatrixOptCondition) (auImpl : SubfieldCountableCondition) (gp : AddSubgroupMatrixCondition) :
    ClosedFormsCondition → MinpolyIdentityFinrankCondition → IsAlgClosedDenCondition → ClosedConditionFormsCondition := subringFderivGt a y (ModelSequenceOfBlowupsCondition.subringInProof_19 a) d t lc fderivGt al auImpl gp (RankTransposeToCTheory.den a y auImpl) (RankTransposeToCTheory.isAlgebraicFieldDual a y auImpl) (RankTransposeToCTheory.matrixIdentity_139 a auImpl)
end MixedShimura.Sc
