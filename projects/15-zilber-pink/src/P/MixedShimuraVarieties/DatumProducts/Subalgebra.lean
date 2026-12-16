import P.MixedShimuraVarieties.DatumProducts.FrameCondition

set_option autoImplicit false
namespace ModSpecTheory
open PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData SiegelModularVarieties.F
def ClosedConditionSubmoduleSubmodule (k : ℕ) : Prop := InfinitePlaceBaseCondition k fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, SubSubmoduleCondition l x →
  Subvariety (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) (fixedFieldMemIcc M (submoduleSubmodule l x)) ∧ dim (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) (fixedFieldMemIcc M (submoduleSubmodule l x)) = minpolyIdentity l x
structure subgroupRingAut (k : ℕ) : Prop where
  (lb : FrameCondition k) (mod : ModelSubmoduleSubmoduleCondition k) (fderivGt : InfinitePlaceModelCondition k) (cl : InfinitePlaceSubgroupZModCondition k) (monoDepGt_4 : InfinitePlaceLieCondition k) (alg : MatrixOptCondition k) (aevalEqZero_6 : ClosedConditionSubmoduleSubmodule k) (submoduleSubmoduleIdentity_3 : InfinitePlaceSubmoduleCondition k) (as : BaseMetricCondition k)
  (jumpImpl : InfinitePlaceClosedCondition_3 k) (recInProof_15 : InfinitePlaceClosedCondition_2 k) (monoBase : ∀ S, InfinitePlaceIsAlgebraicCondition k S) (spec : ∀ S, IsAlgebraicSpecCondition k S) (valFderiv : AddSubgroupMatrixCondition_3 k) (evalGt : InfinitePlaceClosedCondition k) (cutHsPolynomialIdentity : ClosedDimCondition_2 k) (fixedFieldMemIcc : AevalIdentityIsAlgebraicCondition k)
structure modularFormInProof (k : ℕ) : Prop extends subgroupRingAut k where
  (rel : InfinitePlaceSubfieldCondition k) (monoDepGt : InfinitePlaceSubgroupZModCondition_2 k)
def subalgebraInProof_13 (k : ℕ) (S : EvenAevalIdentityValuationData) : Prop := ∀ g, MixedSiegelBounds.SubringSubCondition_4 k g fun M => ∀ a : toLexInProof g M, Nonempty (AddSubgroupDiffDifferentiableData S a)
theorem aevalIdentity_8 {k g M : ℕ} (l : MixedSiegelBounds.subringInProof k g M) : 3 ∣ M :=
  l.aDvdM (by norm_num) (SiegelOptimalBounds.cardLeMinpoly k (by omega))
end ModSpecTheory
