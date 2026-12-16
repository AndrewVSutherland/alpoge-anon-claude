module
public import P.FaltingsHeightBounds.ThetaUniformization.ArithmeticAbelianHeightsCondition5

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix MvPolynomial Complex

variable {g : ℕ}

def MatrixSiegelCondition_169 : Prop :=
  ∀ (g M : ℕ), 0 < M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, SiegelImpl Ω →
    ∀ F : (Fin g → ℂ) → ℂ, Differentiable ℂ F →
    (∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ), F (z + matrixFromCols_5 M Ω m) = F z) →
    ∃ c : ℂ, ∀ z, F z = c

def MatrixSiegelCondition_157 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, SiegelImpl Ω →
    ∀ F : (Fin g → ℂ) → ℂ, Differentiable ℂ F →
    (∀ m z, F (z + matrixFromCols_5 M Ω m) = expInl M Ω 1 m z * F z) →
    ∃ a : CharZeroDerivationRankGermData g M → ℂ, ∀ z, F z = ∑ c, a c * expInProof_2 M Ω z c

def MatrixSiegelCondition_160 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, SiegelImpl Ω →
    ∀ (e : ℕ) (F : (Fin g → ℂ) → ℂ), Differentiable ℂ F →
    (∀ m z, F (z + matrixFromCols_5 M Ω m) = expInl M Ω (e + 2) m z * F z) →
    ∃ (n : ℕ) (A B : Fin n → (Fin g → ℂ) → ℂ), (∀ i, Differentiable ℂ (A i)) ∧
      (∀ i, Differentiable ℂ (B i)) ∧
      (∀ i m z, A i (z + matrixFromCols_5 M Ω m) = expInl M Ω 1 m z * A i z) ∧
      (∀ i m z, B i (z + matrixFromCols_5 M Ω m) = expInl M Ω (e + 1) m z * B i z) ∧
      ∀ z, F z = ∑ i, A i z * B i z

def ArithmeticAbelianHeightsCondition_218 : Prop :=
  MatrixSiegelCondition_169 → MatrixSiegelCondition_157 → MatrixSiegelCondition_160 → MatrixSiegelCondition_164

end Arithmetic.AbelianHeights
