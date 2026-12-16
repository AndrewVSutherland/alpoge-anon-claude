import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.DifferentiableOnVanishingIdeal
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def ContainsSpecialLinearCondition_11 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ c' η : ℝ, c'⁻¹ ≤ SiegelOptimalBounds.E 4 R₀ ∧
  0 < c' ∧ c' ≤ c ∧ 0 < η ∧ SubmoduleMatrixCondition_3 g c c' η

end SiegelModularVarieties
