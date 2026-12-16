module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.MatrixSymplecticGroupCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix

def MatrixSymplecticGroupCondition_2 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      ArithmeticAbelianHeightsCondition_3 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, expInProof_2 M (matrixInProof_64 γ τ) (A *ᵥ z) c = h z * expInProof_2 M τ z c) →
            IsUnit (matrixInProof_87 γ τ).det ∧ A = (matrixInProof_87 γ τ)⁻¹ᵀ

def MatrixSymplecticGroupCondition_6 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      ArithmeticAbelianHeightsCondition_3 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, expInProof_2 M (matrixInProof_64 γ τ) (A *ᵥ z) c = h z * expInProof_2 M τ z c) →
            h 0 ^ 2 = (matrixInProof_87 γ τ).det

end Arithmetic.AbelianHeights

