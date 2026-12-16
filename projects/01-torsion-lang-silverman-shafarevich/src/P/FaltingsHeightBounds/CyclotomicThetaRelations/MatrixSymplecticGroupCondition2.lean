module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition8
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.MatrixSymplecticGroupCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix

def MatrixSymplecticGroupCondition_11 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      ArithmeticAbelianHeightsCondition_3 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, expInProof_2 M (matrixInProof_64 γ τ) (A *ᵥ z) c = h z * expInProof_2 M τ z c) →
            h 0 ^ 2 * A.det = 1

end Arithmetic.AbelianHeights
