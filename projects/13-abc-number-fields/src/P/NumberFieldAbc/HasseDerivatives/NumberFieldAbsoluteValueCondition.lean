import P.NumberFieldAbc.HasseDerivatives.XPowCompCharmatrix
import P.NumberFieldAbc.HasseDerivatives.CharpolyCharmatrixApply
import P.NumberFieldAbc.HasseDerivatives.ArithmeticOneCondition

section

noncomputable section
namespace Arithmetic.One
namespace MvPolynomialFactorialCondition
open Polynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition CoeCompRingHomApplyNatDegreeHasseTheory

theorem mvPolynomialCoeff_4 (D d : ℕ) (i : ℕ) :
    MvPolynomialCastRingHomCondition_2 D 0 (3 * d + 2) ((arithmeticOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).coeff
        i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ :=
    MvPolynomial.X none ^ d + ∑ j : Fin d, MvPolynomial.X (some j) * MvPolynomial.X none ^ (j : ℕ)
  have hQ : Arithmetic.V.EffectiveForm.Bounded (3 * d + 2) Q := by
    refine boundedDegree (g := 2 * d + 1) (by omega) (boundedDegree_6 (g := 2 * d)
      (boundedDegree (g := d * 1) (by omega) ?_)
      (boundedDegree (g := d + (Finset.univ : Finset (Fin d)).card) (by simp; omega)
        (boundedDegreeMembership_2 _ _ fun j _ => ?_)))
    · exact boundedDegree_4 (boundedDegreeMvPolynomial (σ := Option (Fin d)) none) d
    · exact boundedDegree (g := 1 + (j : ℕ) * 1) (by have := j.2; omega)
        (boundedDegree_3 (boundedDegreeMvPolynomial _) (boundedDegree_4 (boundedDegreeMvPolynomial _) _))
  have hmapImpl : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
      arithmeticOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) := by
    simp [Q, arithmeticOne_3, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
        Polynomial.map_sum]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (optionEquivLeftInProof hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← hmapImpl, coeff_map]

theorem mvPolynomialCoeff_5 (D d : ℕ) (i : ℕ) :
    MvPolynomialCastRingHomCondition_2 D 0 (3 * d + 2) (((-1) ^ d *
        (arithmeticOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
      (1 - X)).coeff i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ := MvPolynomial.C ((-1 : ℤ) ^ d) *
    ((1 - MvPolynomial.X none) ^ d + ∑ j : Fin d,
        MvPolynomial.X (some j) * (1 - MvPolynomial.X none) ^ (j : ℕ))
  have h1 : Arithmetic.V.EffectiveForm.Bounded 2 (1 - MvPolynomial.X none : MvPolynomial (Option (Fin d)) ℤ) := by
    rw [sub_eq_add_neg, ← MvPolynomial.C_1]
    exact boundedDegree_6 (boundedDegreeMvPolynomial_4 (by norm_num)) (boundedDegree_5 (boundedDegreeMvPolynomial _))
  have hQ : Arithmetic.V.EffectiveForm.Bounded (3 * d + 2) Q := by
    refine boundedDegree (g := 0 + (3 * d + 2)) (by omega)
        (boundedDegree_3 (g := 0) (boundedDegreeMvPolynomial_4 (by simp)) ?_)
    refine boundedDegree_6 (g := 3 * d + 1) (boundedDegree (g := d * 2) (by omega) ?_)
      (boundedDegree (g := 2 * d + 1 + (Finset.univ : Finset (Fin d)).card) (by simp; omega)
        (boundedDegreeMembership_2 _ _ fun j _ => ?_))
    · exact boundedDegree_4 h1 d
    · exact boundedDegree (g := 1 + (j : ℕ) * 2) (by have := j.2; omega)
        (boundedDegree_3 (boundedDegreeMvPolynomial _) (boundedDegree_4 h1 _))
  have hmapImpl : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
      (-1) ^ d * (arithmeticOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X) := by
    simp [Q, arithmeticOne_3, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
      Polynomial.map_sum, Polynomial.sum_comp]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (optionEquivLeftInProof hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← hmapImpl, coeff_map]

theorem totalDegreeEqDerivation {σ : Type} {b : ℕ} {F : MvPolynomial σ ℤ} (h : Arithmetic.V.EffectiveForm.Bounded b F) :
    Arithmetic.WittVectorMethod.NumberFieldSide.MatrixDerivationCondition 2 b F := h

theorem powLeFactorial (d : ℕ) : 13 ^ d ≤ (d + 3).factorial ^ 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show d + 1 + 3 = (d + 3) + 1 by ring, Nat.factorial_succ, mul_pow, pow_succ, mul_comm]
    exact Nat.mul_le_mul (le_trans (by norm_num)
        (Nat.pow_le_pow_left (show 4 ≤ d + 3 + 1 by omega) 2)) ih

theorem factorialBound_24 (d x' : ℕ) :
    d.factorial * ((d + 1).factorial ^ 2 - x') + 13 ^ d * d.factorial ^ 2 *
        (3 * d + 2 + d.factorial) ≤
      factorialInProof_3 d := by
  set G := (d + 3).factorial
  have h1 : d.factorial ≤ G := Nat.factorial_le (by omega)
  have h2 : (d + 1).factorial ≤ G := Nat.factorial_le (by omega)
  have h6Impl : 6 ≤ G := by
    have h := Nat.factorial_le (show 3 ≤ d + 3 by omega)
    have h3 : Nat.factorial 3 = 6 := rfl
    omega
  have h3 : 3 * d + 2 ≤ G := by
    have hf : d + 2 ≤ (d + 2).factorial := Nat.self_le_factorial _
    have hG : G = (d + 3) * (d + 2).factorial := Nat.factorial_succ (d + 2)
    nlinarith
  have hA : d.factorial * ((d + 1).factorial ^ 2 - x') ≤ G * G ^ 2 :=
    Nat.mul_le_mul h1 ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left h2 2))
  have hB : 13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial) ≤ G ^ 2 * G ^ 2 * (G + G) :=
    Nat.mul_le_mul (Nat.mul_le_mul (powLeFactorial d) (Nat.pow_le_pow_left h1 2))
        (Nat.add_le_add h3 h1)
  have hG : G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) ≤ G ^ 6 := by
    have h5 : G ^ 3 ≤ G ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    calc G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) = G ^ 3 + 2 * G ^ 5 := by ring
      _ ≤ 3 * G ^ 5 := by omega
      _ ≤ G * G ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ = G ^ 6 := by ring
  exact (Nat.add_le_add hA hB).trans hG

end MvPolynomialFactorialCondition

open MvPolynomialFactorialCondition CoeCompRingHomApplyNatDegreeHasseTheory Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition in
theorem factorialBoundFactorial : MvPolynomialFactorialCondition := by
  refine ⟨fun R S _ _ _ _ φ d t => MapFlatMapLengthFlatMapTheory.polynomialMapMulEq φ t, fun d => ?_⟩
  intro 𝒮
  refine ⟨MapFlatMapLengthFlatMapTheory.factorialBound_9 _, fun f hf =>
    ⟨XPowCompNatDegreeHasseDerivLeTheory.mvPolynomialLeFactorial d f hf, ?_⟩⟩
  have hD0 : 0 < d.factorial := Nat.factorial_pos d
  have key : ∃ x', x' + 1 ≤ d.factorial ^ 2 * (0 + 1) ∧
      MvPolynomialCastRingHomCondition_2 d.factorial x' (13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial)) f := by
    simp only [𝒮, rangeCoeffSymbols, List.mem_append] at hf
    rcases hf with hf | hf
    · exact coeffLeFactorial hD0 d 0 _ _ dvd_rfl (XPowCompNatDegreeHasseDerivLeTheory.mvPolynomialNatDegree d).1 (by simp)
        (mvPolynomialCoeff_4 _ d) f hf
    · exact coeffLeFactorial hD0 d 0 _ _ dvd_rfl (XPowCompNatDegreeHasseDerivLeTheory.mvPolynomialNatDegree_2 d).1 (by simp)
        (mvPolynomialCoeff_5 _ d) f hf
  obtain ⟨x', hx', hs⟩ := key
  have hE : x' ≤ (d + 1).factorial ^ 2 := by
    have := Nat.pow_le_pow_left (Nat.factorial_le (show d ≤ d + 1 by omega)) 2
    omega
  obtain ⟨F, hF, hb⟩ := hs.totalDegreeInProof ((d + 1).factorial ^ 2 - x')
  rw [Nat.add_sub_cancel' hE] at hF
  refine ⟨F, totalDegreeEqDerivation (boundedDegree (factorialBound_24 d x') hb), ?_⟩
  rw [hF, MvPolynomial.smul_eq_C_mul]

end Arithmetic.One

end

end

section

noncomputable section
namespace Arithmetic.One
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
        mul_assoc,
      Units.mul_inv, mul_one]
  rw [hconj, Matrix.charpoly_units_conj, ← Matrix.charpoly_transpose]
  have hT : (aeval (matrixInProof_458 a) h).transpose.IsUpperTriangular := fun i j (hij : j < i) =>
    (aevalEqEval_19 hL h).1 (show OrderDual.toDual i < OrderDual.toDual j from hij)
  refine (Matrix.charpoly_of_isUpperTriangular _ hT).trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [Matrix.transpose_apply, (aevalEqEval_19 hL h).2]
  simp [matrixInProof_458]

end Arithmetic.One

end

end

section

noncomputable section
namespace Arithmetic.One
open Polynomial Arithmetic.WittVectorMethod.NumberFieldSide

namespace ArithmeticRelativeFormCondition_4

theorem monicEqD {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] {d : ℕ} (t : Fin d → R) :
    (arithmeticOne_3 t).Monic ∧ (arithmeticOne_3 t).natDegree = d := by
  have h := degree_sum_fin_lt t
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [arithmeticOne_3, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem polynomialMapSumGt_2 {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (f : R →+* S)
    {d : ℕ} (t : Fin d → R) : (arithmeticOne_3 t).map f = arithmeticOne_3 (fun l => f (t l)) := by
  simp [arithmeticOne_3, Polynomial.map_sum]

theorem matrixIdentity_170 {F L : Type} [Field F] [NumberField F] [Field L]
    [CharZero L] {d : ℕ}
    (σ : Fin d → (F →ₐ[ℚ] L)) (e : Module.Basis (Fin d) ℚ F) (x : F) :
    (Matrix.of fun i j => σ i (e j)) * (Algebra.leftMulMatrix e x).map (algebraMap ℚ L) =
      Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j) := by
  ext i j
  have h : σ i (x * e j) = ∑ k, σ i (e k) * algebraMap ℚ L (e.repr (x * e j) k) := by
    conv_lhs => rw [← e.sum_repr (x * e j)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.of_apply, ← map_mul, h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  rfl

theorem matrixNeZero_9 {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L]
    {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (e : Module.Basis (Fin d) ℚ F) :
    (Matrix.of fun i j => σ i (e j)).det ≠ 0 := by
  have hT : (Matrix.of fun i j => σ i (e j)) =
      (Algebra.embeddingsMatrixReindex ℚ L e σ).transpose := by
    ext i j
    rfl
  rw [hT, Matrix.det_transpose]
  intro h0
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ L e σ
  rw [h0, zero_pow two_ne_zero, ← map_zero (algebraMap ℚ L)] at h
  exact Algebra.discr_not_zero_of_basis ℚ e ((algebraMap ℚ L).injective h)

theorem lmulEqProd {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L]
    {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x : F) (hd : Module.finrank ℚ F = d) :
    (Algebra.lmul ℚ F x).charpoly.map (algebraMap ℚ L) = ∏ i, (X - C (σ i x)) := by
  let e : Module.Basis (Fin d) ℚ F := Module.finBasisOfFinrankEq ℚ F hd
  have hQ : IsUnit (Matrix.of fun i j => σ i (e j)).det := (matrixNeZero_9 σ e).isUnit
  have hM : (Algebra.leftMulMatrix e x).map (algebraMap ℚ L) =
      (Matrix.of fun i j => σ i (e j))⁻¹ *
        (Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j)) := by
    rw [← matrixIdentity_170 (fun i => σ i) e x, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul ℚ F x) e, ← Algebra.leftMulMatrix_apply,
    ← Matrix.charpoly_map, hM, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hQ,
    Matrix.mul_one, Matrix.charpoly_diagonal]

theorem rootsEqMultiset {R : Type} [CommRing R] [IsDomain R] {d : ℕ} (v : Fin d → R) :
    (∏ i, (X - C (v i))).roots = Multiset.map v Finset.univ.val := by
  have h := roots_multiset_prod_X_sub_C (Multiset.map v Finset.univ.val)
  rwa [Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod] at h

theorem univEqMultiset {α : Type} [DecidableEq α] {d : ℕ} (f : Fin d → α) (c : α) :
    (Finset.univ.filter fun j => f j = c).card =
        Multiset.count c (Multiset.map f Finset.univ.val) := by
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ => eq_comm

theorem existsCardCardSubtype {α : Type} [DecidableEq α] {d : ℕ} (f g : Fin d → α)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ e : Fin d ≃ Fin d, ∀ i, g (e i) = f i := by
  have hc : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := fun c => by
    rw [Fintype.card_subtype, Fintype.card_subtype, univEqMultiset, univEqMultiset, h]
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), Equiv.ofFiberEquiv_map _⟩

def powerSeriesDualNumber (L : Type) [CommRing L] : PowerSeries L →+* DualNumber L where
  toFun f := TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr (PowerSeries.coeff 1 f)
  map_one' := by ext <;> simp [PowerSeries.coeff_one]
  map_mul' f g := by
    ext
    · simp
    · simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp

theorem trivSqZeroExtIdentity {L : Type} [CommRing L] (f : PowerSeries L) :
    powerSeriesDualNumber L f = TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr
        (PowerSeries.coeff 1 f) :=
  rfl

theorem evalEqDerivative_4 {L : Type} [CommRing L] (P U : L[X]) (y b : L) :
    (eval (TrivSqZeroExt.inl y + TrivSqZeroExt.inr b)
      (P.map (TrivSqZeroExt.inlHom L L) + C DualNumber.eps * U.map
          (TrivSqZeroExt.inlHom L L))).snd =
      (derivative P).eval y * b + U.eval y := by
  have hsq : (TrivSqZeroExt.inr b : DualNumber L) ^ 2 = 0 := by
    rw [sq, TrivSqZeroExt.inr_mul_inr]
  have hinl : ∀ Q : L[X], eval (TrivSqZeroExt.inl y) (Q.map (TrivSqZeroExt.inlHom L L)) =
      TrivSqZeroExt.inl (Q.eval y) := fun Q => eval_map_apply (TrivSqZeroExt.inlHom L L) y
  rw [eval_add_of_sq_eq_zero _ _ _ hsq]
  simp [derivative_map, hinl]
  ring

theorem trivSqZeroExtEqDualNumber {L : Type} [CommRing L] (b : L) :
    (TrivSqZeroExt.inr b : DualNumber L) = DualNumber.eps * TrivSqZeroExt.inl b := by
  ext <;> simp

end ArithmeticRelativeFormCondition_4

end Arithmetic.One

end

end

section

noncomputable section
namespace Arithmetic.Variants.Toolkit.SymbolBound
open Polynomial NumberField Arithmetic.One Arithmetic.WittVectorMethod.NumberFieldSide

def NumberFieldAbsoluteValueCondition_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ),
    IsNonarchimedean w →
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L)
      (w' : AbsoluteValue L ℝ),
    IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z

end Arithmetic.Variants.Toolkit.SymbolBound

end

end
