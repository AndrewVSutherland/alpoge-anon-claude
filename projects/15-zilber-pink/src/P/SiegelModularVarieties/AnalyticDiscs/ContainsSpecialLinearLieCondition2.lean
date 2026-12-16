import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.SiegelModularVarieties.SiegelComplexStructures.ContainsSpecialLinearCardCondition
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def ContainsSpecialLinearLieCondition_2 : Prop := ∀ g, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 1 R₀ ∧
  ∀ (𝔥 𝔫 : Lie g) τ N, SubSubmoduleCondition 𝔥 τ → SubSubmoduleCondition 𝔫 τ → 𝔫 ≤ 𝔥 → 𝔥 ≤ 𝔫.normalizer →
  (∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A}) →
  MatrixSubmoduleCondition (𝔥 : Set (matrixSymplecticGroup g ℚ)) N → ∃ N' ≤ (N + 2) ^ c, MatrixSubmoduleCondition (𝔫 : Set (matrixSymplecticGroup g ℚ)) N'

end SiegelModularVarieties
