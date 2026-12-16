import P.MixedShimuraVarieties.JacobiForms.MvPolynomialEmb
import P.MixedShimuraVarieties.JacobiForms.WittVectorSubmodule
import P.MixedShimuraVarieties.JacobiForms.MapsToMulVecSub
import P.MixedShimuraVarieties.JacobiForms.EqvCondition
import P.MixedShimuraVarieties.JacobiForms.SubringFderivGtMap

set_option autoImplicit false
namespace MixedShimura.C
open PureShimura

theorem embDom (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (y : SubgroupZModSpanIdentityDerivation) (sumMemMap : SubMembershipIsFormCondition) (traceMemSpan : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (l2Impl : MinpolyIdentityIsOpenCondition) (expLeNorm : IsOpenIsConnectedCondition_2) (monoImageSubsetIff : IsCompactSubgroupCondition) (mapDomainEqDegree : MeasurableSpaceMeasureCondition) (intermediateFieldIdentity : StarRingEndNcardCondition)
    (fderivGt : InfinitePlaceModelCondition) (finsuppStrictBound : InfinitePlaceSubmoduleCondition) (emb : MinpolyIdentityFinrankCondition) (dom : IsAlgClosedDenCondition) (aut : SubfieldCountableCondition) (iffClosedForms : ClosedFormsCondition) (grp : AddSubgroupMatrixCondition) (valFderiv : AddSubgroupMatrixCondition_3) (evalGt : InfinitePlaceClosedCondition) (mod : ModelSubmoduleSubmoduleCondition) (alg : MatrixOptCondition)
    (S : EvenAevalIdentityValuationData) (sp : IsAlgebraicSpecCondition S) (inlEqPow : BallCondition S) (zp : ZilberPink) : SubgroupPtsCondition ∧ CardDimCondition ∧ SubgroupPtsCondition_4 :=
  mvPolynomialEmb a x y traceMemSpan l1 finsuppStrictBound emb dom aut iffClosedForms grp valFderiv evalGt mod alg (C2Impl.ackMembership_3 a)
    (Sc.wittVectorSubmodule a x (ModelSequenceOfBlowupsCondition.subringInProof_19 a) sumMemMap traceMemSpan monoImageSubsetIff fderivGt alg aut grp (RankTransposeToCTheory.den a x aut) (RankTransposeToCTheory.isAlgebraicFieldDual a x aut) (RankTransposeToCTheory.matrixIdentity_139 a aut) iffClosedForms emb) S
    (T.eqvCondition a x y l2Impl traceMemSpan l1 expLeNorm mapDomainEqDegree intermediateFieldIdentity mod fderivGt alg finsuppStrictBound S sp inlEqPow) zp

end MixedShimura.C
