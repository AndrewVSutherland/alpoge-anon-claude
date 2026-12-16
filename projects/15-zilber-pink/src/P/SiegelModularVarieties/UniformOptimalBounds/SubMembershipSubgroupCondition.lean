import P.SiegelModularVarieties.UniformOptimalBounds.IteratedTower

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.X
open SiegelModularVarieties

def SubMembershipSubgroupCondition_6 : Prop := ∀ g M, 0 < M → subMembership g ∣ M → ∀ Γ : Subgroup (submoduleAddSubmonoid g), (∀ γ : submoduleAddSubmonoid g, CoreCondition M γ.1 1 → γ ∈ Γ) →
  ∀ V, ClosedImpl (formsImpl Γ) V → ∀ δ D K, IntermediateFieldAdjoinCondition D K → MvPolynomialEvalCondition_9 K M δ V → ∀ W, ClosedConditionCondition (formsImpl Γ) Γ V W →
    MvPolynomialEvalCondition_9 Set.univ M (iteratedTower 12 (submoduleInProof g M δ 1 * D + M ^ (2 * g) + M + 65536)) W

end SiegelOptimalBounds.X
