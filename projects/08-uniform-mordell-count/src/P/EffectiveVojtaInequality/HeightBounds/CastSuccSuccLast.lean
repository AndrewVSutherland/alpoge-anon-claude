module
public import P.EffectiveVojtaInequality.HeightBounds.SuccLastCastSucc

@[expose] public section

namespace Arithmetic.V.LastSumUnivCastSuccTheory

open MvPolynomial AbcStatement

variable (k : ℕ)

theorem subIdentity_84 {K : Type} [Field K] [Algebra ℚ K] (D : Derivation ℚ K K) {a b : K} (ha : a ≠ 0)
    (hb : b ≠ 0) : D (a / b) / (a / b) = D a / a - D b / b := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, smul_eq_mul, smul_eq_mul] at h
  have key : D (a / b) = (D a - a / b * D b) / b := by
    rw [eq_div_iff hb]
    linear_combination -h
  rw [key]
  field_simp

theorem matrixEqSum_17 {K : Type} [Field K] (d w v : Fin k → K) (hd : ∀ i, d i ≠ 0) :
    (Matrix.of fun i j => (if i = j then d i else 0) + w i * v j).det =
      (∏ i, d i) * (1 + ∑ i, v i * (w i / d i)) := by
  have h : (Matrix.of fun i j => (if i = j then d i else 0) + w i * v j) =
      Matrix.diagonal d * (1 + Matrix.replicateCol (Fin 1) (fun i => w i / d i) * Matrix.replicateRow (Fin 1) v) := by
    ext i j
    rw [Matrix.diagonal_mul]
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_singleton]
    split_ifs with hij
    · subst hij; field_simp [hd i]
    · field_simp [hd i]; ring
  rw [h, Matrix.det_mul, Matrix.det_diagonal]
  congr 1
  have h1 := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) (fun i => w i / d i) v
  rw [dotProduct] at h1
  convert h1 using 3
  ext i j
  simp [Matrix.mul_apply]

section EvaluationFoldrAppendTheory

variable {k}

theorem basisDerivationEqZero (j : Fin k) : basisDerivation_5 k j (algebraMapMvPolynomial_2 k 0) = 0 := by
  simp [algebraMapMvPolynomial_2]

theorem castSuccIdentity_8 (i j : Fin k) :
    basisDerivation_5 k j (algebraMapMvPolynomial_2 k i.castSucc.succ) = if i = j then 1 else 0 := by
  rw [algebraMapMvPolynomial_2, mvPolynomialIdentity_155, basisDerivationIdentity]

theorem lastIdentity_13 (j : Fin k) : basisDerivation_5 k j (algebraMapMvPolynomial_2 k (Fin.last (k + 1))) = -1 := by
  simp [algebraMapMvPolynomial_2, basisDerivationIdentity]

end EvaluationFoldrAppendTheory

def castSuccSucc_3 : Fin (k + 2) → Fin k → Fin (k + 2) × Fin (k + 2) :=
  Fin.cases (fun j => (j.castSucc.succ, Fin.last (k + 1)))
    (Fin.lastCases (motive := fun _ => Fin k → Fin (k + 2) × Fin (k + 2)) (fun j => (j.castSucc.succ, 0))
      (fun m j => if j = m then (Fin.last (k + 1), 0) else (j.castSucc.succ, 0)))

noncomputable def arithmeticInProof_195 (o : Fin (k + 2)) (j : Fin k) : FractionRingMvPolynomialCarrier_3 k :=
  algebraMapMvPolynomial_2 k (castSuccSucc_3 k o j).1 / algebraMapMvPolynomial_2 k (castSuccSucc_3 k o j).2

def lastInProof_2 (o : Fin (k + 2)) : ℚ := if o = Fin.last (k + 1) then 1 else -1

section SubgroupCoreConditionCondition

variable {k}

theorem castSuccIdentity_12 (i j : Fin k) :
    basisDerivation_5 k j (algebraMapMvPolynomial_2 k i.castSucc.succ) / algebraMapMvPolynomial_2 k i.castSucc.succ =
      if i = j then (algebraMapMvPolynomial_2 k i.castSucc.succ)⁻¹ else 0 := by
  rw [castSuccIdentity_8]; split_ifs <;> simp

theorem lastIdentity_10 (j : Fin k) :
    basisDerivation_5 k j (algebraMapMvPolynomial_2 k (Fin.last (k + 1))) / algebraMapMvPolynomial_2 k (Fin.last (k + 1)) =
      -(algebraMapMvPolynomial_2 k (Fin.last (k + 1)))⁻¹ := by
  rw [lastIdentity_13, neg_div, one_div]

theorem oneIdentity_355 : algebraMapMvPolynomial_2 k 0 = 1 := by simp [algebraMapMvPolynomial_2]

theorem prodEqCastSucc : ∏ i, algebraMapMvPolynomial_2 k i =
    (∏ i : Fin k, algebraMapMvPolynomial_2 k i.castSucc.succ) * algebraMapMvPolynomial_2 k (Fin.last (k + 1)) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc, oneIdentity_355, one_mul, Fin.succ_last]

theorem castSuccEqLast_2 : ∑ i : Fin k, algebraMapMvPolynomial_2 k i.castSucc.succ =
    -1 - algebraMapMvPolynomial_2 k (Fin.last (k + 1)) := by
  have h := sumEqZero_7 k
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, oneIdentity_355, Fin.succ_last] at h
  linear_combination h

theorem castSuccNeZero : ∏ i : Fin k, algebraMapMvPolynomial_2 k i.castSucc.succ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => valueNeZero_112 k _

theorem subIdentityEq (o : Fin (k + 2)) (i j : Fin k) :
    basisDerivation_5 k j (arithmeticInProof_195 k o i) / arithmeticInProof_195 k o i =
      basisDerivation_5 k j (algebraMapMvPolynomial_2 k (castSuccSucc_3 k o i).1) / algebraMapMvPolynomial_2 k (castSuccSucc_3 k o i).1 -
        basisDerivation_5 k j (algebraMapMvPolynomial_2 k (castSuccSucc_3 k o i).2) / algebraMapMvPolynomial_2 k (castSuccSucc_3 k o i).2 :=
  subIdentity_84 _ (valueNeZero_112 k _) (valueNeZero_112 k _)

theorem matrixEqLast_2 (o : Fin (k + 2)) :
    (Matrix.of fun i j => basisDerivation_5 k j (arithmeticInProof_195 k o i) / arithmeticInProof_195 k o i).det * ∏ i, algebraMapMvPolynomial_2 k i =
      lastInProof_2 k o * algebraMapMvPolynomial_2 k o := by
  have hs0 := valueNeZero_112 k (Fin.last (k + 1))
  have ht0Impl : ∀ i : Fin k, (algebraMapMvPolynomial_2 k i.castSucc.succ)⁻¹ ≠ 0 :=
    fun i => inv_ne_zero (valueNeZero_112 k _)
  have hP := castSuccNeZero (k := k)
  rw [prodEqCastSucc]
  induction o using Fin.cases with
  | zero =>
    have hM : (Matrix.of fun i j => basisDerivation_5 k j (arithmeticInProof_195 k 0 i) / arithmeticInProof_195 k 0 i) =
        Matrix.of fun i j => (if i = j then (algebraMapMvPolynomial_2 k i.castSucc.succ)⁻¹ else 0) +
          (algebraMapMvPolynomial_2 k (Fin.last (k + 1)))⁻¹ * 1 := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, subIdentityEq]
      simp only [castSuccSucc_3, Fin.cases_zero]
      rw [castSuccIdentity_12, lastIdentity_10]
      ring
    have h0 : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := fun h => by simpa using congrArg Fin.val h
    rw [hM, matrixEqSum_17 k _ _ _ ht0Impl, Finset.prod_inv_distrib, lastInProof_2, if_neg h0, oneIdentity_355]
    have hS : ∑ i : Fin k, 1 * ((algebraMapMvPolynomial_2 k (Fin.last (k + 1)))⁻¹ / (algebraMapMvPolynomial_2 k i.castSucc.succ)⁻¹) =
        (∑ i : Fin k, algebraMapMvPolynomial_2 k i.castSucc.succ) / algebraMapMvPolynomial_2 k (Fin.last (k + 1)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [hS, castSuccEqLast_2]
    field_simp
    ring
  | succ o =>
    induction o using Fin.lastCases with
    | last =>
      have hM : (Matrix.of fun i j => basisDerivation_5 k j (arithmeticInProof_195 k (Fin.last k).succ i) /
            arithmeticInProof_195 k (Fin.last k).succ i) =
          Matrix.of fun i j => (if i = j then (algebraMapMvPolynomial_2 k i.castSucc.succ)⁻¹ else 0) + 0 * 0 := by
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply, subIdentityEq]
        simp only [castSuccSucc_3, Fin.cases_succ, Fin.lastCases_last]
        rw [castSuccIdentity_12, basisDerivationEqZero]
        ring
      rw [hM, matrixEqSum_17 k _ _ _ ht0Impl, Finset.prod_inv_distrib, lastInProof_2, if_pos (Fin.succ_last k)]
      rw [Fin.succ_last]
      simp only [zero_mul, zero_div, Finset.sum_const_zero, add_zero, mul_one, Rat.cast_one, one_mul]
      field_simp
    | cast m =>
      have hM : (Matrix.of fun i j => basisDerivation_5 k j (arithmeticInProof_195 k m.castSucc.succ i) /
            arithmeticInProof_195 k m.castSucc.succ i) =
          Matrix.of fun i j => (if i = j then (algebraMapMvPolynomial_2 k i.castSucc.succ)⁻¹ else 0) +
            (if i = m then 1 else 0) * (-(algebraMapMvPolynomial_2 k (Fin.last (k + 1)))⁻¹ -
              if j = m then (algebraMapMvPolynomial_2 k m.castSucc.succ)⁻¹ else 0) := by
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply, subIdentityEq]
        simp only [castSuccSucc_3, Fin.cases_succ, Fin.lastCases_castSucc]
        by_cases himImpl : i = m
        · subst himImpl
          simp only [if_true]
          rw [lastIdentity_10, basisDerivationEqZero]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        · simp only [if_neg himImpl]
          rw [castSuccIdentity_12, basisDerivationEqZero]
          ring
      have hNeInProof : m.castSucc.succ ≠ Fin.last (k + 1) := by
        rw [← Fin.succ_last]; exact fun h => (Fin.castSucc_lt_last m).ne (Fin.succ_injective _ h)
      rw [hM, matrixEqSum_17 k _ _ _ ht0Impl, Finset.prod_inv_distrib, lastInProof_2, if_neg hNeInProof]
      have hS : ∑ i : Fin k, (-(algebraMapMvPolynomial_2 k (Fin.last (k + 1)))⁻¹ -
            if i = m then (algebraMapMvPolynomial_2 k m.castSucc.succ)⁻¹ else 0) *
            ((if i = m then 1 else 0) / (algebraMapMvPolynomial_2 k i.castSucc.succ)⁻¹) =
          (-(algebraMapMvPolynomial_2 k (Fin.last (k + 1)))⁻¹ - (algebraMapMvPolynomial_2 k m.castSucc.succ)⁻¹) *
            algebraMapMvPolynomial_2 k m.castSucc.succ := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro i _ hi; simp [hi]
        · simp
      rw [hS]
      have hm0 := valueNeZero_112 k m.castSucc.succ
      field_simp
      ring

theorem pairLast (o : Fin (k + 2)) :
    @Eq (FractionRingMvPolynomialCarrier_3 k) ((pairInProof_5 k).matrixDet (arithmeticInProof_195 k o))
      (lastInProof_2 k o * algebraMapMvPolynomial_2 k o / ∏ i, algebraMapMvPolynomial_2 k i) :=
  eq_div_of_mul_eq (Finset.prod_ne_zero_iff.2 fun i _ => valueNeZero_112 k i)
    (matrixEqLast_2 o)

end SubgroupCoreConditionCondition

end Arithmetic.V.LastSumUnivCastSuccTheory
