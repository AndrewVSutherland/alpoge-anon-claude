import P.SiegelModularVarieties.UniformOptimalBounds.IteratedTower

set_option autoImplicit false
namespace SiegelOptimalBounds
open SiegelModularVarieties

def SubgroupClosedCondition_2 (g M : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ Γ : Subgroup (submoduleAddSubmonoid g), (∀ γ : submoduleAddSubmonoid g, CoreCondition M γ.1 1 → γ ∈ Γ) → ∀ V, ClosedImpl (formsImpl Γ) V → ∀ δ, MvPolynomialEvalCondition_9 Set.univ M δ V →
    {W | ClosedConditionCondition (formsImpl Γ) Γ V W}.Finite ∧ {W | ClosedConditionCondition (formsImpl Γ) Γ V W}.ncard ≤ C δ ∧
      ∀ W, ClosedConditionCondition (formsImpl Γ) Γ V W → MvPolynomialEvalCondition_10 Set.univ M (dim (formsImpl Γ) W) (C δ) W

def AckCondition_2 : Prop := ∀ g M, 0 < M → subMembership g ∣ M → SubgroupClosedCondition_2 g M fun δ => ack 8 (δ + M)

end SiegelOptimalBounds
