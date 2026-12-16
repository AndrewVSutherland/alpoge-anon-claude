import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.MumfordTateHeights.ThetaFunctions.DualAddSubgroup
set_option autoImplicit false
noncomputable section
namespace ThetaFunctions
open Matrix Complex

def ContainsSpecialLinearLogCondition_2 : Prop := ∀ n : ℕ, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 1 R₀ ∧
  ∀ (d : ℕ) (η s : ℝ), 0 ≤ η → 0 < s → ∃ M : ℕ, 0 < M ∧
  2 * 2 ^ n * d * (Real.log (2 * M ^ n + 1) + η) + Real.log 3 < M ^ 2 / (90 * s) ∧
  (2 * M ^ n : ℝ) ≤ (d + η + s + 2) ^ c
def ContainsSpecialLinearCardCondition_39 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 2 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η : ℝ)
  (L : AddSubgroup (ι → ℤ)) (N' : ℕ) (ω : ι → ℤ) (W : Submodule ℝ (ι → ℝ)), intermediateFieldInProof E J θ → SubmoduleMvPolynomialCondition k θ η →
  0 < N' → (∀ a : ι → ℤ, N' • a ∈ L) → (∀ a ∈ L, ∃ b : ι → ℤ, a = 2 • b) → ω ∈ L → ω ≠ 0 →
  DualCondition E θ k (fun _ u => ∀ a ∈ L, u *ᵥ a ∈ L) → IsLeast (submoduleInProof_80 J (toSubmoduleInProof ω)) W →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + detIdentity E J (toSubmoduleInProof ω) + 2) ^ c ∧
    ∀ w ∈ W, ∀ w' ∈ W, Dual E L w → Dual E L w' → ∃ z : ℤ, δ * subringIdentity E w w' = z

end ThetaFunctions
