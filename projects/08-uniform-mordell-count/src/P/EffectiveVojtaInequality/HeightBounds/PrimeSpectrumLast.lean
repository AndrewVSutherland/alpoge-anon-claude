module
public import P.EffectiveVojtaInequality.HeightBounds.CastSuccSuccLast

@[expose] public section

namespace Arithmetic.V.LastSumUnivCastSuccTheory

open MvPolynomial AbcStatement

variable {k : ℕ}

noncomputable def arithmeticInProof_255 (i : Fin (k + 2)) : FractionRingMvPolynomialCarrier_3 k :=
  algebraMapMvPolynomial_2 k i / ∏ j, algebraMapMvPolynomial_2 k j

theorem chartMembership_2 (b i : Fin (k + 2)) :
    algebraMapMvPolynomial_2 k i / algebraMapMvPolynomial_2 k b ∈ (pairInProof_5 k).chart b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

theorem isPrimeNeTop_3 {b : Fin (k + 2)} {q : PrimeSpectrum ((pairInProof_5 k).chart b)}
    {y : FractionRingMvPolynomialCarrier_3 k} (h : y ∈ (pairInProof_5 k).chart b) : (pairInProof_5 k).ChartAsIdealCondition b q y :=
  ⟨1, fun h1 => q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one), by
    change (1 : FractionRingMvPolynomialCarrier_3 k) * y ∈ _
    rw [one_mul]; exact h⟩

theorem prodMemChart (b a l : Fin (k + 2)) :
    (∏ i, algebraMapMvPolynomial_2 k i / algebraMapMvPolynomial_2 k b) * (algebraMapMvPolynomial_2 k a / algebraMapMvPolynomial_2 k l) ∈
      (pairInProof_5 k).chart b := by
  have hl := valueNeZero_112 k l
  have hb := valueNeZero_112 k b
  have h : (∏ i, algebraMapMvPolynomial_2 k i / algebraMapMvPolynomial_2 k b) * (algebraMapMvPolynomial_2 k a / algebraMapMvPolynomial_2 k l) =
      (algebraMapMvPolynomial_2 k a / algebraMapMvPolynomial_2 k b) *
        ∏ i ∈ Finset.univ.erase l, algebraMapMvPolynomial_2 k i / algebraMapMvPolynomial_2 k b := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => algebraMapMvPolynomial_2 k i / algebraMapMvPolynomial_2 k b)
      (Finset.mem_univ l)]
    field_simp
  rw [h]
  exact mul_mem (chartMembership_2 b a) (Subalgebra.prod_mem _ fun i _ => chartMembership_2 b i)

theorem powMemChart_7 {b : Fin (k + 2)} {y z : FractionRingMvPolynomialCarrier_3 k} (h : y * z ∈ (pairInProof_5 k).chart b) :
    y ^ 1 * z ∈ (pairInProof_5 k).chart b := by
  rwa [pow_one]

theorem powMemChart_5 {b : Fin (k + 2)} {y z w : FractionRingMvPolynomialCarrier_3 k}
    (h : y * (w / z) ∈ (pairInProof_5 k).chart b) : y ^ 1 * (z / w)⁻¹ ∈ (pairInProof_5 k).chart b := by
  rwa [pow_one, inv_div]

theorem aevalDivNeZero (b : Fin (k + 2)) (q : PrimeSpectrum ((pairInProof_5 k).chart b)) (a l : Fin (k + 2)) :
    (pairInProof_5 k).AevalCondition_8 b q (algebraMapMvPolynomial_2 k a / algebraMapMvPolynomial_2 k l) := by
  have hg : ∀ j : Fin (pairInProof_5 k).r,
      @Eq (FractionRingMvPolynomialCarrier_3 k) (aeval (fun i => (pairInProof_5 k).x i / (pairInProof_5 k).x b) ((pairInProof_5 k).g j))
        (∏ i, algebraMapMvPolynomial_2 k i / algebraMapMvPolynomial_2 k b) := by
    intro j
    change aeval (fun i => algebraMapMvPolynomial_2 k i / algebraMapMvPolynomial_2 k b) (mvPolynomialInProof_399 k) = _
    simp [mvPolynomialInProof_399]
  refine ⟨div_ne_zero (valueNeZero_112 k a) (valueNeZero_112 k l), fun j => ⟨1, ?_, ?_⟩⟩
  · apply isPrimeNeTop_3
    rw [hg]
    exact powMemChart_7 (prodMemChart b a l)
  · apply isPrimeNeTop_3
    rw [hg]
    exact powMemChart_5 (prodMemChart b l a)

noncomputable def pairMatrixDet (o : Fin (k + 2)) : FractionRingMvPolynomialCarrier_3 k := (pairInProof_5 k).matrixDet (arithmeticInProof_195 k o)

theorem lastIdentity_11 (o : Fin (k + 2)) :
    pairMatrixDet o = lastInProof_2 k o * algebraMapMvPolynomial_2 k o / ∏ i, algebraMapMvPolynomial_2 k i :=
  pairLast o

noncomputable def lastInProof_5 (i b o : Fin (k + 2)) : FractionRingMvPolynomialCarrier_3 k :=
  if o = b then 0 else if o = Fin.last (k + 1) then -(algebraMapMvPolynomial_2 k i / algebraMapMvPolynomial_2 k b)
    else algebraMapMvPolynomial_2 k i / algebraMapMvPolynomial_2 k b

theorem lastIdentity_15 (i b : Fin (k + 2)) :
    arithmeticInProof_255 i = ∑ o : Fin (k + 2), lastInProof_5 i b o * pairMatrixDet o := by
  have hP : ∏ j, algebraMapMvPolynomial_2 k j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => valueNeZero_112 k j
  have hb := valueNeZero_112 k b
  simp only [lastIdentity_11, arithmeticInProof_255, lastInProof_5]
  have htermImpl : ∀ o : Fin (k + 2), (if o = b then (0 : FractionRingMvPolynomialCarrier_3 k) else
      if o = Fin.last (k + 1) then -(algebraMapMvPolynomial_2 k i / algebraMapMvPolynomial_2 k b)
        else algebraMapMvPolynomial_2 k i / algebraMapMvPolynomial_2 k b) *
        (lastInProof_2 k o * algebraMapMvPolynomial_2 k o / ∏ j, algebraMapMvPolynomial_2 k j) =
      -(algebraMapMvPolynomial_2 k i / algebraMapMvPolynomial_2 k b) * algebraMapMvPolynomial_2 k o / ∏ j, algebraMapMvPolynomial_2 k j -
        if o = b then -(algebraMapMvPolynomial_2 k i / algebraMapMvPolynomial_2 k b) * algebraMapMvPolynomial_2 k o /
          ∏ j, algebraMapMvPolynomial_2 k j else 0 := by
    intro o
    unfold lastInProof_2
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun o _ => htermImpl o, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ b,
    if_pos (Finset.mem_univ b), ← Finset.sum_div, ← Finset.mul_sum, sumEqZero_7]
  field_simp
  ring

theorem powEqLast (i b : Fin (k + 2)) :
    arithmeticInProof_255 i / algebraMapMvPolynomial_2 k b ^ 0 =
      ∑ o : Fin (k + 2), lastInProof_5 i b o * ∏ _e : Fin 1, pairMatrixDet o := by
  rw [pow_zero, div_one, lastIdentity_15 i b]
  simp

theorem lastUnfold (i : Fin (k + 2)) :
    (pairInProof_5 k).AevalConditionMatrixDetCondition 1 0 (arithmeticInProof_255 i) := by
  intro b q
  refine ⟨k + 2, lastInProof_5 i b, fun o _ => arithmeticInProof_195 k o, ?_, ?_, ?_⟩
  · intro o
    apply isPrimeNeTop_3
    unfold lastInProof_5
    split_ifs
    · exact zero_mem _
    · exact neg_mem (chartMembership_2 b i)
    · exact chartMembership_2 b i
  · intro o _ j
    exact aevalDivNeZero b q _ _
  · exact powEqLast i b

end Arithmetic.V.LastSumUnivCastSuccTheory
