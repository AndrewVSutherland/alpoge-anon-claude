module
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.MatrixSymplecticGroupCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

def ExpMatrixCondition (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) : Prop :=
  ∀ z : Fin g → ℂ,
    expInProof_18 (matrixInProof_64 γ τ) 0 0 ((matrixInProof_87 γ τ)⁻¹ᵀ *ᵥ z) *
        exp (-(Real.pi * I * (z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
          (matrixInProof_87 γ τ)⁻¹ᵀ) *ᵥ z))) =
      s * expInProof_18 τ 0 0 z

def MatrixSymplecticGroupCondition_22 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    γ ∈ symplecticGroup (Fin g) ℤ → ArithmeticAbelianHeightsCondition_3 K γ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ s : ℂ, ExpMatrixCondition γ τ s →
        s ^ 2 = (matrixInProof_87 γ τ).det

def MatrixSymplecticGroupCondition_7 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
    γ ∈ symplecticGroup (Fin g) ℤ → ArithmeticAbelianHeightsCondition_3 2 γ → ∃ c : ℂ,
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ s : ℂ, ExpMatrixCondition γ τ s →
        s ^ 2 = c * (matrixInProof_87 γ τ).det

def MatrixSymplecticGroupCondition_19 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    γ ∈ symplecticGroup (Fin g) ℤ → ArithmeticAbelianHeightsCondition_3 K γ →
      ∃ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ ∧ ∃ s : ℂ, ExpMatrixCondition γ τ s ∧
        s ^ 2 = (matrixInProof_87 γ τ).det

def MatrixSymplecticGroupCondition_13 : Prop :=
  ∀ (g : ℕ) (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
    γ₁ ∈ symplecticGroup (Fin g) ℤ → γ₂ ∈ symplecticGroup (Fin g) ℤ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ s₁ s₂ : ℂ,
        ExpMatrixCondition γ₁ (matrixInProof_64 γ₂ τ) s₁ → ExpMatrixCondition γ₂ τ s₂ →
          ExpMatrixCondition (γ₁ * γ₂) τ (s₁ * s₂)

def ArithmeticAbelianHeightsCondition_378 : Prop :=
  MatrixSymplecticGroupCondition_7 → MatrixSymplecticGroupCondition_19 → MatrixSymplecticGroupCondition_22

end Arithmetic.AbelianHeights

