module

public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition7

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix

def MatrixSymplecticGroupCondition_16 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      ArithmeticAbelianHeightsCondition_3 (M * N) γ →
      ∃ (ε : CharZeroDerivationRankGermData g M → ℂ) (A : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ)
        (h : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → ℂ),
        (∀ c c', ArithmeticAbelianHeightsCondition_10 M N c c' → ε c = ε c') ∧ ContinuousOn A {τ | SiegelImpl τ} ∧
        ContinuousOn h {x | SiegelImpl x.1} ∧
        ∀ τ, SiegelImpl τ → ∀ z, h (τ, z) ≠ 0 ∧
          ∀ c, expInProof_2 M (matrixInProof_64 γ τ) (A τ *ᵥ z) c =
            h (τ, z) * ε c * expInProof_2 M τ z c

def ArithmeticAbelianHeightsCondition_343 : Prop :=
  MatrixIsSymmCondition_2 → MatrixSiegelCondition_67 → MatrixSiegelCondition_48 → MatrixSiegelCondition_52 →
    MatrixSiegelCondition_32 → MatrixSiegelCondition_17 → MatrixSiegelCondition_36 →
    MatrixSymplecticGroupCondition_16 → MatrixSiegelCondition_41 → MatrixSiegelCondition_142

end Arithmetic.AbelianHeights
