module
public import P.FaltingsHeightBounds.ThetaUniformization.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix MvPolynomial Complex

variable {g : ℕ}

def matrixFromCols_5 (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (m : Fin g ⊕ Fin g → ℤ) : Fin g → ℂ :=
  (M : ℂ) • (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ)

def expInl (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (e : ℕ) (m : Fin g ⊕ Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  exp (e * (-(Real.pi * I * ((fun j => (M : ℂ) * m (Sum.inl j)) ⬝ᵥ
      Ω *ᵥ fun j => (M : ℂ) * m (Sum.inl j))) -
    2 * Real.pi * I * ((fun j => (M : ℂ) * m (Sum.inl j)) ⬝ᵥ z)))

def MatrixSiegelCondition_183 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, SiegelImpl Ω →
    ∀ G H : (Fin g → ℂ) → ℂ, Differentiable ℂ G → Differentiable ℂ H → (∃ z, H z ≠ 0) →
    (∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ),
      G (z + matrixFromCols_5 M Ω m) * H z = G z * H (z + matrixFromCols_5 M Ω m)) →
    ∃ (α : (Fin g ⊕ Fin g → ℤ) → ℂ) (β : (Fin g ⊕ Fin g → ℤ) → Fin g → ℂ)
      (A B : (Fin g → ℂ) → ℂ), Differentiable ℂ A ∧ Differentiable ℂ B ∧ (∃ z, B z ≠ 0) ∧
      (∀ m z, A (z + matrixFromCols_5 M Ω m) = exp (α m + β m ⬝ᵥ z) * A z) ∧
      (∀ m z, B (z + matrixFromCols_5 M Ω m) = exp (α m + β m ⬝ᵥ z) * B z) ∧
      ∀ z, G z * B z = H z * A z

def MatrixSiegelCondition_165 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, SiegelImpl Ω →
    ∀ (α : (Fin g ⊕ Fin g → ℤ) → ℂ) (β : (Fin g ⊕ Fin g → ℤ) → Fin g → ℂ)
      (B : (Fin g → ℂ) → ℂ), Differentiable ℂ B → (∃ z, B z ≠ 0) →
    (∀ m z, B (z + matrixFromCols_5 M Ω m) = exp (α m + β m ⬝ᵥ z) * B z) →
    ∃ (e : ℕ) (S : (Fin g → ℂ) → ℂ), Differentiable ℂ S ∧ (∃ z, S z ≠ 0) ∧
      ∀ m z, S (z + matrixFromCols_5 M Ω m) * exp (α m + β m ⬝ᵥ z) = expInl M Ω e m z * S z

def MatrixSiegelCondition_164 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, SiegelImpl Ω →
    ∀ (e : ℕ) (F : (Fin g → ℂ) → ℂ), Differentiable ℂ F →
    (∀ m z, F (z + matrixFromCols_5 M Ω m) = expInl M Ω e m z * F z) →
    ∃ P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ, P.IsHomogeneous e ∧
      ∀ z, F z = eval (fun c => expInProof_2 M Ω z c) P

def ArithmeticAbelianHeightsCondition_304 : Prop :=
  MatrixSiegelCondition_183 → MatrixSiegelCondition_165 → MatrixSiegelCondition_164 → MatrixSiegelCondition_161

end Arithmetic.AbelianHeights
