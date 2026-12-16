import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Frey–Mazur over ℚ, for primes above an explicit bound: a standalone statement, over Mathlib only. -/

namespace FreyMazurRationals
open WeierstrassCurve Polynomial
open scoped Classical

def FreyMazurRatAbove (B : ℕ) : Prop :=
  ∀ (W₁ W₂ : WeierstrassCurve ℚ) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → p.Prime → B < p →
    (∃ (e₁ : (Fin 2 → ZMod p) →+ (W₁.baseChange (AlgebraicClosure ℚ)).toAffine.Point)
      (e₂ : (Fin 2 → ZMod p) →+ (W₂.baseChange (AlgebraicClosure ℚ)).toAffine.Point),
      (Function.Injective e₁ ∧ ∀ T, p • T = 0 → T ∈ e₁.range) ∧
      (Function.Injective e₂ ∧ ∀ T, p • T = 0 → T ∈ e₂.range) ∧
      ∀ (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) a b,
        Affine.Point.map (W' := W₁) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) (e₁ a) = e₁ b →
        Affine.Point.map (W' := W₂) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) (e₂ a) = e₂ b) →
      ∃ (φ : (W₁.baseChange (AlgebraicClosure ℚ)).toAffine.Point →+
          (W₂.baseChange (AlgebraicClosure ℚ)).toAffine.Point) (f g : ℚ[X]), Finite φ.ker ∧
        (∀ (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) P,
          φ (Affine.Point.map (W' := W₁) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) P) =
            Affine.Point.map (W' := W₂) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) (φ P)) ∧
        ∀ P, φ P ≠ 0 → aeval (P.xRep 0) g ≠ 0 ∧ (φ P).xRep 0 * aeval (P.xRep 0) g = aeval (P.xRep 0) f

def Statement : Prop := FreyMazurRatAbove (2 ^ 2 ^ 161)

end FreyMazurRationals
