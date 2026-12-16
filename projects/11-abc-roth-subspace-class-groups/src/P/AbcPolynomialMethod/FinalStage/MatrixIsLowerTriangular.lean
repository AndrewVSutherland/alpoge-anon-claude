import P.AbcPolynomialMethod.FinalStage.ArithmeticOneCondition

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.FinalStage
open Polynomial

variable {R : Type} [CommRing R]

private def arithmeticOne_6 {n : ℕ} (a : Fin n → R) (i : ℕ) : R := if h : i < n then a ⟨i, h⟩ else 0

private def rangeInProof_56 {n : ℕ} (a : Fin n → R) (k : ℕ) : R[X] :=
  ∏ i ∈ Finset.range k, (X - C (arithmeticOne_6 a i))

private theorem rangeIdentity_75 {n : ℕ} (a : Fin n → R) (k : ℕ) :
    rangeInProof_56 a (k + 1) = rangeInProof_56 a k * (X - C (arithmeticOne_6 a k)) :=
  Finset.prod_range_succ _ _

private theorem rangeMonic {n : ℕ} (a : Fin n → R) (k : ℕ) : (rangeInProof_56 a k).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

private theorem rangeEqK [Nontrivial R] {n : ℕ} (a : Fin n → R) (k : ℕ) :
    (rangeInProof_56 a k).natDegree = k := by
  rw [rangeInProof_56, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

private theorem rangeEqProd {n : ℕ} (a : Fin n → R) : rangeInProof_56 a n = ∏ i,
    (X - C (a i)) := by
  rw [rangeInProof_56, ← Fin.prod_univ_eq_prod_range]
  simp [arithmeticOne_6]

private def matrixInProof_430 {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i k => (rangeInProof_56 a k).coeff i

private def matrixInProof_458 {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j k => if j = k then a k else if (j : ℕ) = k + 1 then 1 else 0

private theorem isUnitMatrix_5 [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    IsUnit (matrixInProof_430 a) := by
  have ht := Matrix.matrixOfPolynomials_isUpperTriangular (fun k : Fin n => rangeInProof_56 a k)
    fun k => (rangeEqK a k).le
  rw [Matrix.isUnit_iff_isUnit_det, matrixInProof_430, Matrix.det_of_isUpperTriangular ht]
  have hd : ∀ k : Fin n, (rangeInProof_56 a k).coeff k = 1 := fun k => by
    have := (rangeMonic a k).coeff_natDegree
    rwa [rangeEqK] at this
  simp [hd]

private theorem coeffIdentity_93 {n : ℕ} (g p : R[X]) (i : Fin n) :
    ∑ j, matrixNatDegree n g i j * p.coeff j = (X * p).coeff i - g.coeff i * p.coeff (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [Fin.sum_univ_castSucc]
  simp only [matrixNatDegree, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, add_tsub_cancel_right]
  have hNeInProof : ∀ j : Fin m, ¬ (j : ℕ) + 1 = m + 1 := fun j => by have := j.isLt; omega
  simp only [hNeInProof, ite_false, ite_true, ite_mul, one_mul, zero_mul]
  induction i using Fin.cases with
  | zero => simp
  | succ i =>
    rw [Finset.sum_eq_single i]
    · simp [coeff_X_mul]; ring
    · intro j _ hj
      have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
      simp [this]
    · simp

private theorem matrixIdentity_506 [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    matrixNatDegree n (∏ i, (X - C (a i))) * matrixInProof_430 a = matrixInProof_430 a * matrixInProof_458 a := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [matrixInProof_430, Matrix.of_apply]
  rw [coeffIdentity_93]
  have hsplit : ∀ j : Fin n, (rangeInProof_56 a j).coeff i * matrixInProof_458 a j k =
      (if j = k then (rangeInProof_56 a k).coeff i * a k else 0) +
        (if (j : ℕ) = k + 1 then (rangeInProof_56 a j).coeff i else 0) := fun j => by
    simp only [matrixInProof_458, Matrix.of_apply]
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hk : arithmeticOne_6 a k = a k := by simp [arithmeticOne_6]
  have hsucc := congrArg (fun p => p.coeff (i : ℕ)) (rangeIdentity_75 a k)
  simp only [hk, mul_sub, coeff_sub, coeff_mul_C] at hsucc
  rw [← rangeEqProd, mul_comm (rangeInProof_56 a k) X] at *
  by_cases hlt : (k : ℕ) + 1 < n
  · rw [Finset.sum_eq_single ⟨k + 1, hlt⟩]
    · have h0 : (rangeInProof_56 a k).coeff (n - 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [rangeEqK]; omega)
      simp only [ite_true, h0, mul_zero, sub_zero]
      rw [hsucc]; ring
    · intro j _ hj
      have : ¬ (j : ℕ) = k + 1 := fun h => hj (Fin.ext h)
      simp [this]
    · simp
  · have hn : n = (k : ℕ) + 1 := by have := k.isLt; omega
    have h1 : (rangeInProof_56 a k).coeff    (n - 1) = 1 := by
      have := (rangeMonic a k).coeff_natDegree
      rw [rangeEqK] at this
      rwa [show n - 1 = (k : ℕ) by omega]
    have hz : ∀ j : Fin n, ¬ (j : ℕ) = k + 1 := fun j => by have := j.isLt; omega
    simp only [hz, ite_false, Finset.sum_const_zero, add_zero, h1, mul_one]
    rw [congrArg (rangeInProof_56 a) hn, hsucc]; ring

private theorem mulIdentity_439 {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular)
    (hB : B.IsLowerTriangular) (i : Fin n) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hB (show OrderDual.toDual i < OrderDual.toDual j from h), mul_zero]
    · rw [hA (show OrderDual.toDual j < OrderDual.toDual i from h), zero_mul]
  · simp

private theorem aevalEqEval_19 {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular)
    (h : R[X]) : (aeval A h).IsLowerTriangular ∧ ∀ i, aeval A h i i = h.eval (A i i) := by
  induction h using Polynomial.induction_on with
  | C c =>
    rw [aeval_C, Matrix.algebraMap_eq_diagonal]
    exact ⟨Matrix.blockTriangular_diagonal _, fun i => by simp⟩
  | add p q hp hq =>
    rw [map_add]
    exact ⟨hp.1.add hq.1, fun i => by simp [hp.2, hq.2]⟩
  | monomial k c ih =>
    have he : aeval A (C c * X ^ (k + 1)) = aeval A (C c * X ^ k) * A := by
      simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he]
    exact ⟨ih.1.mul hA, fun i => by
      rw [mulIdentity_439 ih.1 hA, ih.2]; simp [pow_succ, mul_assoc]⟩

private theorem aevalIdentity_186 {n : ℕ} {M P L : Matrix (Fin n) (Fin n) R} (hML : M * P = P * L)
    (h : R[X]) : aeval M h * P = P * aeval L h := by
  induction h using Polynomial.induction_on with
  | C c => simp [Algebra.commutes]
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial k c ih =>
    have he : ∀ A : Matrix (Fin n) (Fin n) R, aeval A (C c * X ^ (k + 1)) =
        aeval A (C c * X ^ k) * A := by
      intro A; simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he, he, mul_assoc, hML, ← mul_assoc, ih, mul_assoc]

theorem matrixIsLowerTriangular : IsDomainAevalCondition := by
  intro R _ _ _ n a h
  obtain ⟨U, hU⟩ := isUnitMatrix_5 a
  have hL : (matrixInProof_458 a).IsLowerTriangular :=
      fun j k (hjk : OrderDual.toDual k < OrderDual.toDual j) => by
    have hEquivEqBy_2 : j < k := hjk
    have h1 : j ≠ k := hEquivEqBy_2.ne
    have h2 : ¬ (j : ℕ) = k + 1 := by have : (j : ℕ) < k := hEquivEqBy_2; omega
    simp [matrixInProof_458, h1, h2]
  have hconj : aeval (matrixNatDegree n (∏ i, (X - C (a i)))) h =
      (U : Matrix (Fin n) (Fin n) R) * aeval (matrixInProof_458 a) h * (U : Matrix (Fin n) (Fin n) R)⁻¹ := by
    rw [hU, ← aevalIdentity_186 (matrixIdentity_506 a) h, ← hU, ← Matrix.coe_units_inv,
      mul_assoc, Units.mul_inv, mul_one]
  rw [hconj, Matrix.charpoly_units_conj, ← Matrix.charpoly_transpose]
  have hT : (aeval (matrixInProof_458 a) h).transpose.IsUpperTriangular := fun i j (hij : j < i) =>
    (aevalEqEval_19 hL h).1 (show OrderDual.toDual i < OrderDual.toDual j from hij)
  refine (Matrix.charpoly_of_isUpperTriangular _ hT).trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [Matrix.transpose_apply, (aevalEqEval_19 hL h).2]
  simp [matrixInProof_458]

end ExplicitBounds.NumberFieldAbc.FinalStage
