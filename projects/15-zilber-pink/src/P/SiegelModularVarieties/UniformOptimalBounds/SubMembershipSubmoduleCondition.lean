import P.SiegelModularVarieties.UniformOptimalBounds.IteratedTower

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.X
open SiegelModularVarieties
variable {g : ℕ}

def NcardFormsCondition (Γ : Subgroup (submoduleAddSubmonoid g)) (K : Set ℂ) (M : ℕ) (ω ω' : ℝ) (S V : Set (Pt g)) : Prop :=
  ∃ 𝒬 : Set (Set (Pt g)), 𝒬.Finite ∧ (𝒬.ncard : ℝ) ≤ ω ∧
    (∀ Q ∈ 𝒬, MaximalClosedConditionCondition (formsImpl Γ) Γ S V Q ∧ MvPolynomialEvalCondition_10 K M (dim (formsImpl Γ) Q) ω Q ∧
      ∃ T, IsLeast {T | ArithmeticActionCondition Γ T ∧ Q ⊆ T} T ∧ LieArithmeticActionCondition_2 Γ ω' T) ∧
    ∀ W, MaximalClosedConditionCondition (formsImpl Γ) Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def SubgroupCoreConditionCondition_3 (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (submoduleAddSubmonoid g), (∀ γ : submoduleAddSubmonoid g, CoreCondition M γ.1 1 → γ ∈ Γ) → ∀ S V, ArithmeticActionCondition Γ S → ClosedImpl (formsImpl Γ) V → V ⊆ S →
    ∀ δ D e K, 0 < e → IntermediateFieldAdjoinCondition D K → MvPolynomialEvalCondition_9 K M δ V →
      NcardFormsCondition Γ K M (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) S V

def SubMembershipSubmoduleCondition : Prop := ∀ g M, 0 < M → subMembership g ∣ M → SubgroupCoreConditionCondition_3 g M (submoduleInProof g M) (zilberPinkHeightsIdentity M)

end SiegelOptimalBounds.X
