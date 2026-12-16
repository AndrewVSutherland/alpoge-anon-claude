module
public import P.FaltingsHeightBounds.ThetaUniformization.ArithmeticAbelianHeightsCondition9

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

def expInProof_79 (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (k : ℕ) (a : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  ∑' ℓ : Fin g → ℤ, let u : Fin g → ℂ := fun j => (M : ℂ) * ℓ j + (a j : ℂ) / (k * M)
    exp (Real.pi * I * k * (u ⬝ᵥ Ω *ᵥ u) + 2 * Real.pi * I * k * (u ⬝ᵥ z))

def MatrixSiegelCondition_162 : Prop :=
  ∀ (g M : ℕ), 0 < M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, SiegelImpl Ω →
    ∀ (k : ℕ), 0 < k → ∀ a : Fin g → ℤ, Differentiable ℂ (expInProof_79 M Ω k a) ∧
      ∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ),
        expInProof_79 M Ω k a (z + matrixFromCols_5 M Ω m) =
          expInl M Ω k m z * expInProof_79 M Ω k a z

def MatrixSiegelCondition_151 : Prop :=
  ∀ (g M : ℕ), 0 < M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, SiegelImpl Ω →
    ∀ (k : ℕ), 0 < k → ∀ F : (Fin g → ℂ) → ℂ, Differentiable ℂ F →
    (∀ m z, F (z + matrixFromCols_5 M Ω m) = expInl M Ω k m z * F z) →
    ∃ c : (Fin g → Fin (k * M ^ 2)) → ℂ,
      ∀ z, F z = ∑ a, c a * expInProof_79 M Ω k (fun j => (a j : ℤ)) z

def MatrixSiegelCondition_170 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, SiegelImpl Ω →
    ∀ (e : ℕ) (c : Fin g → ℤ),
    ∃ coeff : (Fin g → Fin (M ^ 2)) → (Fin g → Fin ((e + 1) * M ^ 2)) → ℂ, ∀ z,
      expInProof_79 M Ω (e + 2) c z = ∑ a, ∑ b, coeff a b *
        (expInProof_79 M Ω 1 (fun j => (a j : ℤ)) z *
          expInProof_79 M Ω (e + 1) (fun j => (b j : ℤ)) z)

def ArithmeticAbelianHeightsCondition_225 : Prop :=
  MatrixSiegelCondition_162 → MatrixSiegelCondition_151 → MatrixSiegelCondition_170 →
    MatrixSiegelCondition_160

end Arithmetic.AbelianHeights
