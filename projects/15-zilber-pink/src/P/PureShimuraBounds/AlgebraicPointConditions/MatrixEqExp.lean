import P.PureShimuraBounds.AlgebraicPointConditions.HImageDisjointAckConditionCondition
import P.PureShimuraBounds.AlgebraicPointConditions.RankCondition

set_option autoImplicit false
namespace PureShimuraBounds.G
open PureShimura PureShimuraBounds.U.idealMvPowerSeries

theorem matrixEqExp : PtsCardCarrierCondition := fun n L J _ J' m M R r θ' ζ k a b => by
  have h := connectedComponentInEqEq L m
  obtain ⟨θ, p, q⟩ : ∃ θ, MvPolynomialIsHomogeneousCondition_20 L (hermitianDomain L J) (complexDimension L J) (congruenceSubgroup L J) θ M R ζ ∧
      rankInProof_3 L (hermitianDomain L J) (complexDimension L J) θ = rankInProof_3 L (hermitianDomain L J') (complexDimension L J') θ' := by
    rw [← h, ← isPreconnectedIsPreconnectedEq L m, ← subMembershipIdentity_4 h]
    exact ⟨θ', (modelIffSubMembership_2 L).1 a, rfl⟩
  refine ⟨θ, (modelIffSubMembership_2 L).2 p, ?_⟩
  unfold ComputableNumberFieldCondition_3 Over IsLeastCondition at b ⊢
  rwa [show cone L J θ = cone L J' θ' from q, ← h, ← subMembershipIdentity_4 h, ← unfoldEqInProof_20 h]

end PureShimuraBounds.G
