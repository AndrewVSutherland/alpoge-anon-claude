import P.PureShimuraVarieties.LieLattices.AtTopIsCompact

set_option autoImplicit false
noncomputable section
namespace PureShimura.AutomorphicForms.IntermediateFieldAdjoinCondition
open Filter Topology

def CastGtAtTopCondition : Prop := ∀ (D : Dt) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∃ (g : FlipCondition D.n ℂ), ∃ O ∈ 𝓝[D.X] y₁,
  ‖D.castGt g y₁‖ = cardEqT D y₁ ∧ ∀ f ∈ D.castGtDet, ∃ E : ℕ → MatrixMvPolynomialCondition D.n ℝ → ℂ, (∀ᶠ k in atTop, D.subringInProof_4 M k (E k) ∧ Bd D k (E k)) ∧
    TendstoUniformlyOn (fun k y => E k y * D.castGt g y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.subMembership M, arithmeticAction γ y ≠ y₁) →
      Tendsto (fun k => ‖E k y‖ ^ 2 * (cardEqT D y * cardEqT D y₁) ^ k) atTop (𝓝 0)
def SubMembershipArithmeticAction : Prop := ∀ (D : Dt) (M : ℕ), 0 < M → 3 ∣ M → ∃ 𝒞 : Set D.IsCompactIndLinearIndependentYData, 𝒞.Finite ∧
  (∀ y ∈ D.X, ∃ γ ∈ D.subMembership M, ∃ a ∈ 𝒞, arithmeticAction γ y ∈ a.set) ∧ ∀ a ∈ 𝒞, ∃ k f, 0 < k ∧ D.subringInProof_4 M k f ∧ SubmoduleCondition a k f


end PureShimura.AutomorphicForms.IntermediateFieldAdjoinCondition
