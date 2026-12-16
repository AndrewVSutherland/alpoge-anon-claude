module
public import P.BombieriLangHeights.AmpleCotangent.ArithmeticAmpleCotangentCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory

open MvPolynomial

variable {K : Type} [Field K] {n : ℕ}

theorem mulIdentity_1185 (G H : Matrix (Fin n) (Fin n) K) (q : MvPolynomial (Fin n) K) :
    subst (G * H) q = subst H (subst G q) := by
  unfold subst
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [aeval_X, AlgHom.comp_apply, map_sum, map_mul, aeval_C, algebraMap_eq, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc]

theorem qIdentity_29 (q : MvPolynomial (Fin n) K) : subst 1 q = q := by
  unfold subst
  have h : (fun i => ∑ j, C ((1 : Matrix (Fin n) (Fin n) K) i j) * X j) = X := by
    funext i
    simp [Matrix.one_apply]
  rw [h, aeval_X_left_apply]

abbrev linearMapDet_4 (G : Matrix (Fin n) (Fin n) K) (N : ℕ) : K := LinearMap.det (mvPolynomialToSumCoordinateRing G N)

private theorem linearMapEqDet_3 (G H : Matrix (Fin n) (Fin n) K) (N : ℕ) :
    linearMapDet_4 (G * H) N = linearMapDet_4 G N * linearMapDet_4 H N := by
  have h : mvPolynomialToSumCoordinateRing (G * H) N = (mvPolynomialToSumCoordinateRing H N).comp (mvPolynomialToSumCoordinateRing G N) := by
    ext q
    simp [mvPolynomialToSumCoordinateRing, mulIdentity_1185]
  rw [linearMapDet_4, h, LinearMap.det_comp, mul_comm]

theorem matrixEqOne_97 (N : ℕ) : linearMapDet_4 (1 : Matrix (Fin n) (Fin n) K) N = 1 := by
  have h : mvPolynomialToSumCoordinateRing (1 : Matrix (Fin n) (Fin n) K) N = LinearMap.id := by
    ext q
    simp [mvPolynomialToSumCoordinateRing, qIdentity_29]
  rw [linearMapDet_4, h, LinearMap.det_id]

theorem matrixIdentity_380 [CharZero K] {i j : Fin n} (hij : i ≠ j) (c : K) :
    Matrix.diagonal (Function.update 1 i 2) * Matrix.transvection i j c *
        Matrix.diagonal (Function.update 1 i 2⁻¹) = Matrix.transvection i j (c + c) := by
  ext a b
  simp only [Matrix.transvection, Matrix.mul_add, Matrix.mul_one, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.add_apply, Matrix.single_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases ha : a = i <;> by_cases hb : b = i <;> subst_vars <;> simp_all [hij.symm] <;>
    split_ifs <;> simp_all [two_mul]

theorem matrixTransvection_6 : CharZeroLinearMapCondition := by
  intro K _ _ n N i j c hij
  set x := linearMapDet_4 (Matrix.transvection i j c) N with hx
  have hsq : x * x = x := by
    have h1 : linearMapDet_4 (Matrix.transvection i j (c + c)) N = x * x := by
      rw [← Matrix.transvection_mul_transvection_same (h := hij), linearMapEqDet_3]
    have h2 : linearMapDet_4 (Matrix.transvection i j (c + c)) N = x := by
      rw [← matrixIdentity_380 hij, linearMapEqDet_3, linearMapEqDet_3, mul_right_comm,
        ← linearMapEqDet_3, Matrix.diagonal_mul_diagonal]
      have hd : (fun a => Function.update (1 : Fin n → K) i 2 a * Function.update (1 : Fin n → K) i 2⁻¹ a) = 1 := by
        funext a
        by_cases ha : a = i
        · subst ha
          simp
        · simp [Function.update_of_ne ha]
      rw [hd, show Matrix.diagonal (1 : Fin n → K) = 1 from Matrix.diagonal_one, matrixEqOne_97, one_mul]
    rw [← h1, h2]
  have hNeInProof : x ≠ 0 := by
    intro h0
    have h := linearMapEqDet_3 (Matrix.transvection i j c) (Matrix.transvection i j (-c)) N
    rw [Matrix.transvection_mul_transvection_same (h := hij), add_neg_cancel, Matrix.transvection_zero, matrixEqOne_97,
      ← hx, h0, zero_mul] at h
    exact one_ne_zero h
  exact mul_left_cancel₀ hNeInProof (by rw [hsq, mul_one])

end Arithmetic.AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory
