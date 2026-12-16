module
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.MatrixSymplecticGroupCondition2
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.HuHcard

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

def MatrixSymplecticGroupCondition_20 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    γ ∈ symplecticGroup (Fin g) ℤ → ArithmeticAbelianHeightsCondition_3 K γ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ z : Fin g → ℂ,
        expInProof_18 (matrixInProof_64 γ τ) 0 0 ((matrixInProof_87 γ τ)⁻¹ᵀ *ᵥ z) ^ 2 =
          (matrixInProof_87 γ τ).det *
            exp (2 * Real.pi * I * (z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
              (matrixInProof_87 γ τ)⁻¹ᵀ) *ᵥ z)) *
            expInProof_18 τ 0 0 z ^ 2

end Arithmetic.AbelianHeights

