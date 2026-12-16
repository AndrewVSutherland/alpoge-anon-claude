module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

def MatrixSiegelCondition_9 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ), SiegelImpl τ →
    ExpCondition_8 2 τ τ z z' → ∃ p q : Fin g → ℤ, z' = z + (2 : ℂ) • toAffinePoint_3 τ p q

def MatrixSiegelCondition_18 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ), 0 < N → 2 ∣ N → SiegelImpl τ →
    ExpCondition_8 N τ τ z z' → ∃ p q : Fin g → ℤ, z' = z + (N : ℂ) • toAffinePoint_3 τ p q

def ArithmeticAbelianHeightsCondition_214 : Prop :=
  MatrixSiegelCondition_9 → MatrixSiegelCondition_3 → MatrixSiegelCondition_18

end Arithmetic.AbelianHeights
