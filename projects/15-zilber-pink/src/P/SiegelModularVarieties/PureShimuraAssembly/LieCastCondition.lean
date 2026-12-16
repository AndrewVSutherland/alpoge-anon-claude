import P.SiegelModularVarieties.PureShimuraAssembly.SumsTailGt
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.StabEqv

set_option autoImplicit false
namespace GivenLeafTheory
open PureShimura

def IdealMembershipAddBoundCondition : Prop := ∀ S, ContainsSpecialLinearCondition S → AffineHeightInlIdentityCondition S
def LieCastCondition : Prop := ∀ _ : ∀ S, ContainsSpecialLinearCondition S, ZilberPink
theorem addBoundCls (ht : H.SubIffHscalarCondition) (sz : ∀ S, H.NumberFieldSubalgebraCondition S) (idealMembership : H.IsConnectedCondition_2) (addBound_3 : F.LieSubmoduleCondition) (hasDerivAtEqEta : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldPrimeCondition) (cls : H.SubringNumberFieldCondition) (s1 : H.arithmeticActionSubring true)
    (s2 : H.arithmeticActionSubring false) (aevalIff_3 : H.CharZeroIsAlgClosedCondition_26) (cjImpl : LieValuationPrimesCondition_2) (matrixInProof_26 : CoreConditionSpanInsertCondition) (smImpl : ∀ S, H.SubmoduleSubringCondition S) : IdealMembershipAddBoundCondition :=
  MonodromyBounds.idealMembershipAddBound ht sz idealMembership addBound_3 hasDerivAtEqEta cls s1 s2 aevalIff_3 cjImpl matrixInProof_26 smImpl
theorem linearIndependentIff (g : DomIntegralIdentityFinFaceData) (s : MatrixSubmoduleCondition_2) (h : IdealMembershipAddBoundCondition) : LieCastCondition := fun e => s.elim fun S => g ⟨S, e S, h S (e S)⟩

end GivenLeafTheory
