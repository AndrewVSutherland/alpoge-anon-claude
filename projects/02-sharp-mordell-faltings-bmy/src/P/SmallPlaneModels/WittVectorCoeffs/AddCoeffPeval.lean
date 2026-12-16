module

public import P.SmallPlaneModels.WittVectorCoeffs.ArithmeticCondition

@[expose] public section

namespace Arithmetic.CurveReduction.RootParFinrankBoundJacData

open MvPolynomial WittVector

private theorem depIdentity_10 {p : ℕ} {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (a b : R) : f (depInProof_6 p a b) = depInProof_6 p (f a) (f b) := by
  simp [depInProof_6, map_sum, -Nat.cast_div]

variable (p : ℕ) [hp : Fact p.Prime]

private theorem mvPolynomialNeZero_39 : (p : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0 :=
  Nat.cast_ne_zero.2 hp.out.ne_zero

private theorem wittVectorEqRename (hc : PrimeDepCondition_15) :
    wittAdd p 1 = X (0, 1) + X (1, 1) + depInProof_6 p (X (0, 0)) (X (1, 0)) := by
  have h := wittStructureInt_prop p (X (0 : Fin 2) + X 1) 1
  have h0 := wittAdd_zero p
  apply mul_left_cancel₀ (mvPolynomialNeZero_39 p)
  rw [mul_add, mul_add, hc p hp.out]
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  unfold wittAdd at h0 ⊢
  rw [h0] at h
  linear_combination h

private theorem wittVectorEqMvPolynomial_3 :
    wittMul p 1 = X (0, 0) ^ p * X (1, 1) + X (1, 0) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) := by
  have h := wittStructureInt_prop p (X (0 : Fin 2) * X 1) 1
  have h0 := wittMul_zero p
  apply mul_left_cancel₀ (mvPolynomialNeZero_39 p)
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  unfold wittMul at h0 ⊢
  rw [h0] at h
  linear_combination h

theorem addCoeffPeval : ArithmeticCondition_479 := by
  intro hc p _ R _ x y
  constructor
  · simp [add_coeff, wittVectorEqRename p hc, peval, Function.uncurry, depIdentity_10]
  · simp [mul_coeff, wittVectorEqMvPolynomial_3 p, peval, Function.uncurry]

end Arithmetic.CurveReduction.RootParFinrankBoundJacData
