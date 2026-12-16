import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.MumfordTateHeights.SymplecticBlockEmbeddings.LieToR
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.MumfordTateBounds
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def ContainsSpecialLinearLieCondition_3 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ κ : ℕ, κ ≤ SiegelOptimalBounds.E 13 R₀ ∧
  ∀ (𝔩 : Lie g) τ, SubSubmoduleCondition 𝔩 τ →
  (∀ N, MatrixIsSymmHermiteHermiteData c τ → MatrixSubmoduleCondition (mulEqDiagonal 𝔩) N → ThetaFunctions.MatrixDerivationCondition (mulEqDiagonal 𝔩) ((N + 2) ^ κ)) ∧
  ∀ X : ℝ, 0 ≤ X → ThetaFunctions.MatrixDerivationCondition (mulEqDiagonal 𝔩) X → ∃ N : ℕ, MatrixSubmoduleCondition (mulEqDiagonal 𝔩) N ∧ (N : ℝ) ≤ (X + 2) ^ κ
def ContainsSpecialLinearLieCondition_7 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ κ : ℕ, κ ≤ SiegelOptimalBounds.E 14 R₀ ∧
  ∀ (𝔩 : Lie g) τ (N : ℕ) (X : ℝ), MatrixIsSymmHermiteHermiteData c τ → PlaceSubmoduleCondition 𝔩 τ →
  MatrixSubmoduleCondition (mulEqDiagonal 𝔩) N → N ≤ X → ThetaFunctions.MatrixDerivationCondition (ThetaFunctions.subalgebraEnd_2 (-ofRealIdentity τ)) X → ∃ N', EncArrTopEncData τ N' ∧ (N' : ℝ) ≤ (X + 2) ^ κ
def ContainsSpecialLinearLieCondition_11 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ C : ℝ, C ≤ SiegelOptimalBounds.E 12 R₀ ∧
  ∀ (𝔫 𝔷 : Lie g) τ τ' (γ : submoduleAddSubmonoid g) D v, MatrixIsSymmHermiteHermiteData c τ → SubSubmoduleCondition 𝔫 τ →
  SubSubmoduleCondition 𝔷 τ → (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) → τ' ∈ submoduleSubmodule 𝔫 τ → MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ') → AddSubmonoidFormIsHomogeneousData 𝔷 D v →
  ∀ a b i j, |((γ.1 * eNNRealIdentity v (single a b 1) * γ⁻¹.1) i j : ℝ)| ≤ C * D ^ 2
def ContainsSpecialLinearCardCondition_36 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ κ : ℕ, κ ≤ SiegelOptimalBounds.E 15 R₀ ∧
  ∀ (τ : Pt g) (X Y : ℕ), MatrixIsSymmHermiteHermiteData c τ → ∃ S : Finset (Pt g),
  S.card ≤ (X + Y + 2) ^ κ ∧ ∀ 𝔫 t τ' (γ : submoduleAddSubmonoid g), valuationPrimes 𝔫 τ → MatrixSubmoduleCondition (mulEqDiagonal 𝔫) X → τ' ∈ submoduleSubmodule 𝔫 τ → IntermediateFieldMatrixSubmoduleData 𝔫 t τ' →
    |(t * t).trace| ≤ Y → MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ') → arithmeticActionImpl γ.1 τ' ∈ S
def BaseContainsSpecialLinearCondition : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < M → ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → M ≤ R₀ → M ^ (2 * g) ≤ R₀ → ∃ C : ℕ, C ≤ SiegelOptimalBounds.E 1 R₀ ∧
  ∀ (τ : Pt g) (k : snocLast) (S : Finset (Pt g)),
  FiniteDimensional ℚ k → ex (1 / (8 * M ^ 2)) ∈ k →
  (∀ σ, submoduleMatrix_2 k σ → ∃ (τ' : Pt g) (u : _) (γ : submoduleAddSubmonoid g), SrcTgtCoreConditionToRData σ τ τ' u ∧ arithmeticActionImpl γ.1 τ' ∈ S) →
  ∃ k₁, subalgebraInProof M k₁ τ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (C * S.card)
def ContainsSpecialLinearLieCondition_10 : Prop := ∀ g, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → ∃ κ : ℕ, κ ≤ SiegelOptimalBounds.E 16 R₀ ∧
  ∀ (𝔫 : Lie g) τ τ₁ X N₁, SubSubmoduleCondition 𝔫 τ → 𝔫 ≤ subDep τ → τ₁ ∈ submoduleSubmodule 𝔫 τ → MatrixSubmoduleCondition (mulEqDiagonal 𝔫) X →
  EncArrTopEncData τ₁ N₁ → ∃ N, EncArrTopEncData τ N ∧ N ≤ (X + N₁ + 2) ^ κ

end SiegelModularVarieties.MumfordTateBounds
