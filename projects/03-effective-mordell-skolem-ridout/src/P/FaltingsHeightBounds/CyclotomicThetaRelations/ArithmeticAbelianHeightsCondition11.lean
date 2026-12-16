module

public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition12

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

def MvPolynomialMonomialCondition_2 (g M : ℕ) : Prop :=
  0 < M → ∀ (I : Option (Fin g) → CharZeroDerivationRankGermData g M) (b : CharZeroDerivationRankGermData g M),
    ∃ (ι : Type) (ℓ : ι → (MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ ×
        MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) →ₗ[ℂ] ℂ),
      (∀ i m, ℓ i (monomial m 1, 0) ∈ subfieldInProof_15 M ∧
        ℓ i (0, monomial m 1) ∈ subfieldInProof_15 M) ∧
      ∀ A B, MatrixSiegelCondition_77 M I b A B ↔ ∀ i, ℓ i (A, B) = 0

def ArithmeticAbelianHeightsCondition_265 : Prop :=
  ∀ g M : ℕ, MvPolynomialMatrixCondition_3 g M → MatrixMatrixElimCondition g M → MatrixIsSymmCondition_3 g →
    MvPolynomialMonomialCondition_2 g M

end Arithmetic.AbelianHeights
