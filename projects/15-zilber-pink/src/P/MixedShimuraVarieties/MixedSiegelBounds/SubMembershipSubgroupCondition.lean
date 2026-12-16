import P.MixedShimuraVarieties.MixedSiegelBounds.IsLeastSubgroup

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds
open SiegelModularVarieties OptimalSubvarieties MvPolynomial

def SubMembershipSubgroupCondition_3 : Prop := ∀ g r M, 0 < M → subMembership g ∣ M → ∀ Γ : Subgroup (submoduleAddSubmonoid (g + r)), (∀ γ ∈ Γ, baseVarInProof γ) →
  (∀ γ : submoduleAddSubmonoid (g + r), baseVarInProof γ → (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, Closed (detEqUniv g r) (zilberPinkConjectureEqForms Γ) V →
    ∀ (δ : ℕ) (𝒢 : Set (MvPolynomial (elimAddCases g r M) ℂ)), (∀ P ∈ 𝒢, ∃ k ≤ δ, P.IsHomogeneous k) →
      V = {T ∈ detEqUniv g r | ∀ P ∈ 𝒢, eval (xiImpl M T) P = 0} →
      {W | Optimal (detEqUniv g r) (zilberPinkConjectureEqForms Γ) (SubmoduleSpanSubgroupCondition Γ) V W}.Finite ∧
      {W | Optimal (detEqUniv g r) (zilberPinkConjectureEqForms Γ) (SubmoduleSpanSubgroupCondition Γ) V W}.ncard ≤ ack 8 (δ + M + r) ∧
      ∀ W, Optimal (detEqUniv g r) (zilberPinkConjectureEqForms Γ) (SubmoduleSpanSubgroupCondition Γ) V W →
        TotalDegreeTopCondition M (dim (detEqUniv g r) (zilberPinkConjectureEqForms Γ) W) (ack 8 (δ + M + r)) W
def SubMembershipSubgroupCondition_5 : Prop := ∀ g n M, 0 < M → subMembership g ∣ M → ∀ Γ : Subgroup (submoduleAddSubmonoid g),
  (∀ γ : submoduleAddSubmonoid g, (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, Closed (aevalIdentity_23 g n) (fromRowsInProof Γ n) V →
    ∀ (δ : ℕ) (𝒢 : Set (MvPolynomial (elimAddCases g (n + 1) M) ℂ)), (∀ P ∈ 𝒢, ∃ k ≤ δ, P.IsHomogeneous k) →
      (∀ p ∈ aevalIdentity_23 g n, ∀ t, p ∈ V ↔ ∀ P ∈ 𝒢, eval (co M (matrixCons_4 p t)) P = 0) →
      {W | Optimal (aevalIdentity_23 g n) (fromRowsInProof Γ n) (LieSubalgebraSubmoduleCondition_2 Γ) V W}.Finite ∧
      {W | Optimal (aevalIdentity_23 g n) (fromRowsInProof Γ n) (LieSubalgebraSubmoduleCondition_2 Γ) V W}.ncard ≤ ack 8 (δ + M + 2 * n + 2) ∧
      ∀ W, Optimal (aevalIdentity_23 g n) (fromRowsInProof Γ n) (LieSubalgebraSubmoduleCondition_2 Γ) V W →
        MvPolynomialIsHomogeneousCondition_35 M (dim (aevalIdentity_23 g n) (fromRowsInProof Γ n) W) (ack 8 (δ + M + 2 * n + 2)) W
end MixedSiegelBounds
