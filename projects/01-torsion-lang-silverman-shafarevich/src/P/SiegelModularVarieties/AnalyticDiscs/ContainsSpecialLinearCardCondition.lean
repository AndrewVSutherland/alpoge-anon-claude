import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.SiegelSubdomainBounds.SiegelReductionTheory.ToRIsCompact
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def ContainsSpecialLinearCardCondition_16 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → Fintype.card κ ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ c' : ℝ, c'⁻¹ ≤ SiegelOptimalBounds.E 1 R₀ ∧
  0 < c' ∧
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ), submoduleInProof_3 c Q χ → Q.PosDef ∧ submoduleInProof_3 c' Q⁻¹ fun i => (χ i)⁻¹
def ContainsSpecialLinearCardCondition_37 : Prop := ∀ (κ : Type) [Fintype κ] (c : ℝ), 0 < c → ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → Fintype.card κ ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ C : ℝ, C ≤ SiegelOptimalBounds.E 2 R₀ ∧
 
  ∀ (Q : Matrix κ κ ℝ) (χ v : κ → ℝ) (T ν : ℝ), submoduleInProof_3 c Q χ → 0 < T → v ⬝ᵥ Q *ᵥ v ≤ ν →
    (∀ i, T * χ i < 1 → (Q *ᵥ v) i = 0) → ∀ i, v i ^ 2 ≤ C * ν * T
def ContainsSpecialLinearSubmodule_3 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ c' : ℝ, c'⁻¹ ≤ SiegelOptimalBounds.E 2 R₀ ∧
  0 < c' ∧ ∀ τ : Pt g, MatrixIsSymmHermiteHermiteData c τ →
  submoduleInProof_3 c' (matrixInProof_17 τ) (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im) ∧
  ∀ i j, c' * |(ofRealIdentity τ + aevalEqZero_2 (τ.map im)) i j| ≤ 1
def ContainsSpecialLinearCardCondition_14 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → Fintype.card κ ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ C : ℝ, C ≤ SiegelOptimalBounds.E 5 R₀ ∧
 
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ) (ν : ℝ) (𝒜 : Set (Matrix κ κ ℤ)), submoduleInProof_3 c Q χ → 0 < ν →
    (∀ A ∈ 𝒜, ((matrixInProof_33 A)ᵀ * Q * matrixInProof_33 A * Q⁻¹).trace ≤ ν) →
    ∀ A ∈ 𝒜, Q⁻¹ * (matrixInProof_33 A)ᵀ * Q ∈ Submodule.span ℝ (matrixInProof_33 '' 𝒜) → ∀ i j, |(A i j : ℝ)| ≤ C * ν

end SiegelModularVarieties
