import P.MixedShimuraVarieties.MixedSiegelBounds.SubmoduleMatrixSubring
import P.MixedShimuraVarieties.MixedSiegelBounds.SubringSubalgebraCondition
import P.MixedShimuraVarieties.MixedSiegelBounds.OfAssociativeAlgebraOfAssociativeRing

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.JacobiForms
open SiegelModularVarieties Matrix MvPolynomial MixedSiegelBounds MixedSiegelBounds.BaseSubalgebraCondition
open SiegelOptimalBounds (ContainsSpecialLinearImpl E iteratedTower Le addIdentity_3 stepIffWIdentityLe monotoneNatOfLeSuccXBoundLe rBound cardLeMinpoly integralBoundEqMin)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem rootInProof_2 (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (k : ConjData) (b : MvPolynomialSubringCondition_2) (subringInProof_18 : ValuationConditionDifferentiableOn) (go : SubringSubCondition_2) (al : InfinitePlaceSpecCondition 6) (mu' : InfinitePlaceSubCondition 6)
    (z : SubringConditionCondition) : SubMembershipSubgroupCondition_2 ∧ SubMembershipSubgroupCondition_4 :=
  have sp : IsDomainFiniteTypeCondition := fun g M h r 𝔲 D => (al g M h r 𝔲 D).1
  ⟨submoduleMatrixSubring_2 G l k b subringInProof_18 go sp z, ackCondition_3 G l k b subringInProof_18 go sp mu' z⟩
end OptimalSubvarieties.JacobiForms
