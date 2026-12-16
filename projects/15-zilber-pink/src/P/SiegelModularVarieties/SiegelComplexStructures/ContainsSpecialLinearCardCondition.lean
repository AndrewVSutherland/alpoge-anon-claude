import P.SiegelSubdomainBounds.SubdomainZeroEstimates.DifferentiableOnVanishingIdeal

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def ExpSpanBoundCondition : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → ∃ c C : ℝ, 0 < c ∧ ∀ τ ∈ pNeEval g, ∀ T ∈ 𝒯, ∀ Y : ℝ, 0 ≤ Y →
  Real.exp (-Y) * ‖spanBound M τ‖ ^ 4 ^ g ≤ ‖aevalIdentity_3 M T τ‖ → ∃ γ : submoduleAddSubmonoid g, MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ) ∧
    relBoundArithmeticAction (arithmeticActionImpl γ.1 τ) ≤ C * (1 + Y) ∧ ∀ i j, |ofRealIdentity (arithmeticActionImpl γ.1 τ) i j| ≤ C * (1 + Y)
def MetricBallCondition_7 : Prop := ∀ g (τ : ℂ → Pt g), OpensDifferentiableAtToMulData (existsNeZeroInjective τ) → (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ pNeEval g) →
  ∀ t : ℂ, ‖t‖ ≤ 1 / 2 → ((3 : ℝ) • matrixInProof_17 (τ 0) - matrixInProof_17 (τ t)).PosSemidef ∧ ((3 : ℝ) • matrixInProof_17 (τ t) - matrixInProof_17 (τ 0)).PosSemidef
def ContainsSpecialLinearCardCondition : Prop := ∀ g, ∃ c : ℕ, ∀ (𝔥 𝔫 : Lie g) τ N, SubSubmoduleCondition 𝔥 τ → SubSubmoduleCondition 𝔫 τ → 𝔫 ≤ 𝔥 → 𝔥 ≤ 𝔫.normalizer →
  (∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A}) →
  MatrixSubmoduleCondition (𝔥 : Set (matrixSymplecticGroup g ℚ)) N → ∃ N' ≤ (N + 2) ^ c, MatrixSubmoduleCondition (𝔫 : Set (matrixSymplecticGroup g ℚ)) N'

end SiegelModularVarieties
