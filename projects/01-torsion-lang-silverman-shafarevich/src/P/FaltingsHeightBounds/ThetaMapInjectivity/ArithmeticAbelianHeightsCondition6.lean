module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition3

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix

def MatrixSymplecticGroupCondition_24 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
      γ ∈ symplecticGroup (Fin g) ℤ → ArithmeticAbelianHeightsCondition_3 (M * N) γ → SiegelImpl τ →
        ExpCondition_9 M τ (matrixInProof_64 γ τ) → SymplecticGroupSiegelCondition M γ

def ArithmeticAbelianHeightsCondition_94 : Prop :=
  MatrixSymplecticGroupCondition_17 → MatrixSiegelCondition_41 → MatrixSymplecticGroupCondition_24

def MatrixSiegelCondition_117 : Prop :=
  ∀ g : ℕ, ∃ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ ∧
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      matrixInProof_64 γ τ = τ → γ = 1 ∨ γ = -1

def MatrixMatrixCondition_10 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), matrixInProof_64 1 τ = τ

def MatrixSiegelCondition_122 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M), SiegelImpl τ →
    Differentiable ℂ fun z => expInProof_2 M τ z c

def MatrixSiegelCondition_99 : Prop :=
  ∀ (g K : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (κ : (Fin g → ℂ) → ℂ), 0 < K → SiegelImpl τ →
    Differentiable ℂ κ → (∀ z, κ z ≠ 0) →
    (∀ p q : Fin g → ℤ, ∃ (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ (z + (K : ℂ) • toAffinePoint_3 τ p q) = Complex.exp (a ⬝ᵥ z + c) * κ z) →
    ∃ (Q : Matrix (Fin g) (Fin g) ℂ) (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ z = Complex.exp (z ⬝ᵥ Q *ᵥ z + a ⬝ᵥ z + c)

def MatrixSiegelCondition_186 : Prop :=
  ∀ (g N : ℕ) (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), 2 ≤ N → SiegelImpl τ →
    SiegelImpl τ' → (∀ z, ExpCondition_8 N τ τ' z (R *ᵥ z + b)) →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (l : Fin g → ℂ) (c : ℂ), ∀ z,
        expInProof_9 N τ' (R *ᵥ z + b) = Complex.exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c) • expInProof_9 N τ z

def ArithmeticAbelianHeightsCondition_196 : Prop :=
  MatrixSiegelCondition_122 → MatrixSiegelCondition_12 → MatrixSiegelCondition_17 → MatrixIsSymmCondition →
    MatrixSiegelCondition_99 → MatrixSiegelCondition_186

def ArithmeticAbelianHeightsCondition_159 : Prop :=
  MatrixIsSymmCondition → MatrixSiegelCondition_12 → MatrixSiegelCondition_186 → MatrixSiegelCondition_36

end Arithmetic.AbelianHeights
