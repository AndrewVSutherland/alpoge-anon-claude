module
public import P.EllipticGaloisImages.WithoutComplexMultiplication.WithoutComplexMultiplication

@[expose] public section

open Corollaries AbcStatement Matrix Real Module

namespace LargeGaloisImage

def PrimeNumberFieldCondition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) (P : frameInProof) (φ : matrixZMod_2 p)
  (j : K), 37 ≤ p → ι j = modularFormDiscriminant P.τ → AddBoundPderivGtSubmoduleAndData ι P.τ φ → CardFilterCondition p P.τ → finrank ℚ K ≤ p →
  (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) ↔ ArithmeticAbelianHeightsCondition_2 σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆) →
  logDiscr_2 K ≤ 10 ^ 50 * (finrank ℚ K / mulIdentity_5 φ + exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / p ^ (1 / 80 : ℝ)) *
    (ht j + log p ^ 3 + mNePolynomial p j) + 10 * log p ^ 2 * (1 + mNePolynomial p j)

end LargeGaloisImage
