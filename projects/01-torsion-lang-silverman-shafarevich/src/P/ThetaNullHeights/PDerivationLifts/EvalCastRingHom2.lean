module
public import P.ThetaNullHeights.PDerivationLifts.PrimeCharPCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

open MvPolynomial

variable {p : ℕ} {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

private theorem mulLeftCancelCastNeZeroEq (hp : p.Prime) (a b : R) :
    depInProof_6 p a b = depInProof_6 p b a := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero : (p : R) ≠ 0) ?_
  have h₁ := powEqDep hp a b
  have h₂ := powEqDep hp b a
  rw [add_comm b a] at h₂
  linear_combination h₂ - h₁

private theorem addIdentity_1159 (hp : p.Prime) (a b c : R) :
    depInProof_6 p a b + depInProof_6 p (a + b) c = depInProof_6 p b c + depInProof_6 p a (b + c) := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero : (p : R) ≠ 0) ?_
  have h₁ := powEqDep hp a b
  have h₂ := powEqDep hp (a + b) c
  have h₃ := powEqDep hp b c
  have h₄ := powEqDep hp a (b + c)
  rw [add_assoc] at h₂
  linear_combination h₃ + h₄ - h₁ - h₂

private theorem mulEqPow_56 (hp : p.Prime) (a b c : R) :
    depInProof_6 p (c * a) (c * b) = c ^ p * depInProof_6 p a b := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero : (p : R) ≠ 0) ?_
  have h₁ := powEqDep hp (c * a) (c * b)
  have h₂ := powEqDep hp a b
  rw [← mul_add, mul_pow, mul_pow, mul_pow] at h₁
  linear_combination c ^ p * h₂ - h₁

theorem evalCastRingHom_4 : PrimeDepCondition_2 := by
  intro p hp K _ a b c
  let φ := eval₂Hom (Int.castRingHom K) ![a, b, c]
  have hX : ∀ i, φ (X i) = ![a, b, c] i := fun i => eval₂Hom_X' _ _ _
  have h₁ := congrArg φ (mulLeftCancelCastNeZeroEq hp (X 0 : MvPolynomial (Fin 3) ℤ) (X 1))
  have h₂ := congrArg φ (addIdentity_1159 hp (X 0 : MvPolynomial (Fin 3) ℤ) (X 1) (X 2))
  have h₃ := congrArg φ (mulEqPow_56 hp (X 0 : MvPolynomial (Fin 3) ℤ) (X 1) (X 2))
  simp only [map_add, map_mul, map_pow, depIdentity_10, hX] at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

end Arithmetic.AbelianHeights.PDerivationLifts
