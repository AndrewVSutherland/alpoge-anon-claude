module

public import P.ThetaNullHeights.PDerivationLifts.PrimeCharPCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

open MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

private theorem wittVectorEqRename :
    WittVector.wittAdd p 1 = X (0, 1) + X (1, 1) - depInProof_6 p (X (0, 0)) (X (1, 0)) := by
  have key := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
    rename_X, map_natCast] at key
  rw [← WittVector.wittAdd, WittVector.wittAdd_zero, powEqDep hp.out] at key
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0) ?_
  linear_combination key

private theorem wittVectorEqMvPolynomial_3 :
    WittVector.wittMul p 1 = X (0, 0) ^ p * X (1, 1) + X (1, 0) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) := by
  have key := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
    rename_X, map_natCast] at key
  rw [← WittVector.wittMul, WittVector.wittMul_zero] at key
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0) ?_
  linear_combination key

theorem wittVectorAddCoeff : PrimeCharPCondition_81 := by
  intro p _ K _ _
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · rw [WittVector.add_coeff, wittVectorEqRename, WittVector.peval, map_sub, ← AlgHom.coe_toRingHom,
      depIdentity_10]
    simp [Function.uncurry]
  · rw [WittVector.mul_coeff, wittVectorEqMvPolynomial_3]
    simp [WittVector.peval, Function.uncurry]

end Arithmetic.AbelianHeights.PDerivationLifts
