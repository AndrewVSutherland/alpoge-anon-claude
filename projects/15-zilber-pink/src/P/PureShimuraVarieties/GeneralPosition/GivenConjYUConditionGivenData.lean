import P.PureShimuraVarieties.GeneralPosition.YU

set_option autoImplicit false
namespace GivenLeafTheory
open PureShimura

def SubgroupZModCanonicalHeights : Prop := ∀ S, ContainsSpecialLinearPderivCondition S
def DomIntegralIdentityFinFaceData : Prop := (∃ S, ContainsSpecialLinearCondition S ∧ AffineHeightInlIdentityCondition S) → ZilberPink
theorem specTop (h : AdelicGaloisAction.CanonicalHeightsModelCondition) (a : SubmoduleIsHomogeneousCondition) (b : LieDerivationCondition) (c : F.CanonicalHeightsImpl) (d : F.SymplecticGroupSubDepCondition) (e : AdelicGaloisAction.modelInProof_2) (f : AdelicGaloisAction.SubmoduleSubmoduleCondition_2) (t1 : AdelicGaloisAction.LieCastCondition) (t2 : AdelicGaloisAction.T2Impl)
    (t3Impl : AdelicGaloisAction.SpanBoundArithmeticActionCondition) (univPiFinset : AdelicGaloisAction.ArithmeticActionSpanBoundCondition) (ltOfLeOfNeSubAddCancel : AdelicGaloisAction.PrimesIntegralIdentityCondition) (powBoundInProof_10 : AdelicGaloisAction.PrimesSubCondition) : SubgroupZModCanonicalHeights := h a b c d e f t1 t2 t3Impl univPiFinset ltOfLeOfNeSubAddCancel powBoundInProof_10
theorem compactnessRegSpecialise (t : SiegelModularVarieties.F.ModelSpecCondition_4) (spec : IsDomainFiniteTypeCondition) (fixedFieldMemIcc : NumberFieldSubmoduleCondition) (st : BaseSubalgebraCondition) (lt : SubgroupZModCanonicalHeights) (ofRealIdentity : NumberFieldDifferentiableOnCondition_2) : DomIntegralIdentityFinFaceData := fun h =>
  top (fun S => ContainsSpecialLinearCondition S ∧ AffineHeightInlIdentityCondition S) t h spec fixedFieldMemIcc st (fun _ w => w.1) (fun _ w _ => w.2) lt ofRealIdentity
structure GivenConjYUConditionGivenData : Prop where
  given : DomIntegralIdentityFinFaceData
  conj : PureShimura.LieValuationPrimesCondition_2
  fn : PureShimura.YUCondition
  normLePadicAlgCl : PureShimura.CoreConditionCondition
  evalEqSum : PureShimura.CoreConditionSpanInsertCondition
  evalIff_19 : PureShimura.AdelicGaloisAction.ExpSymSubgroupCondition
  leaf : PureShimura.AdelicGaloisAction.PtsFullCondition

end GivenLeafTheory
