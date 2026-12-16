module

public import P.DiophantineApplications.SphereLatticePoints.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.OrderLinearOrderCondition
open MvPolynomial Corollaries.ModelValuationSubringFieldAdjoinData

private def endMvPolynomial_2 (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) (v : Fin 2 ⊕ Fin 10 → ℚ)
    (p : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) : ℚ :=
  ∑ l, v l * aeval P (pderiv (.inr l) p)

private lemma addIdentity_149 (P v) (p q : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    endMvPolynomial_2 P v (p + q) = endMvPolynomial_2 P v p + endMvPolynomial_2 P v q := by
  simp [endMvPolynomial_2, mul_add, Finset.sum_add_distrib]

private lemma subIdentity_34 (P v) (p q : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    endMvPolynomial_2 P v (p - q) = endMvPolynomial_2 P v p - endMvPolynomial_2 P v q := by
  simp [endMvPolynomial_2, mul_sub, Finset.sum_sub_distrib]

private lemma valueEqZero_852 (P v) : endMvPolynomial_2 P v 1 = 0 := by
  simp [endMvPolynomial_2]

private lemma powEqAeval_17 (P v) (p : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    endMvPolynomial_2 P v (p ^ 2) = 2 * aeval P p * endMvPolynomial_2 P v p := by
  simp only [endMvPolynomial_2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sq, Derivation.leibniz]
  simp only [smul_eq_mul, map_add, map_mul]
  ring

private lemma inlEqZero_7 (P v) (j : Fin 4) : endMvPolynomial_2 P v (X (.inl j)) = 0 := by
  simp [endMvPolynomial_2]

private lemma inrIdentity_59 (P v) (l₀ : Fin 2 ⊕ Fin 10) : endMvPolynomial_2 P v (X (.inr l₀)) = v l₀ := by
  rw [endMvPolynomial_2, Finset.sum_eq_single l₀]
  · simp
  · intro l _ hl
    rw [pderiv_X_of_ne (by simpa [eq_comm] using hl)]
    simp
  · simp

private lemma aevalEqSingle (P) (l₀ : Fin 2 ⊕ Fin 10) (p : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    aeval P (pderiv (.inr l₀) p) = endMvPolynomial_2 P (Pi.single l₀ 1) p := by
  rw [endMvPolynomial_2, Finset.sum_eq_single l₀]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

private def arithmeticInProof_316 : Fin 9 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2]

private lemma mvPolynomialEqInr_11 (c : Fin 3) (P v) :
    endMvPolynomial_2 P v (mvPolynomialInProof_239 c 0) = 2 * ∑ i, P (.inr (mvPolynomialInProof_208 c i)) * v (mvPolynomialInProof_208 c i) := by
  simp [mvPolynomialInProof_239, addIdentity_149, subIdentity_34, powEqAeval_17, inlEqZero_7, inrIdentity_59, Fin.sum_univ_three]
  ring

private lemma mvPolynomialEqInr_12 (c : Fin 3) (P v) (k : Fin 9) :
    endMvPolynomial_2 P v (mvPolynomialInProof_239 c k.succ) = v (.inr k.succ) - v (mvPolynomialInProof_208 c (arithmeticInProof_316 k)) := by
  fin_cases k <;>
    simp [mvPolynomialInProof_239, arithmeticInProof_316, addIdentity_149, subIdentity_34, valueEqZero_852, inlEqZero_7, inrIdentity_59]

private lemma mvPolynomialNeInr (c i : Fin 3) (k : Fin 9) : mvPolynomialInProof_208 c i ≠ .inr k.succ := by
  fin_cases c <;> fin_cases i <;> simp [mvPolynomialInProof_208, eq_comm, Fin.succ_ne_zero]

private lemma matrixEqOne_98 (c : Fin 3) (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) :
    ((Matrix.of fun i j => aeval P (pderiv (.inr (.inr j)) (mvPolynomialInProof_239 c i))).submatrix Fin.succ Fin.succ).det
      = 1 := by
  rw [← Matrix.det_one (n := Fin 9) (R := ℚ)]
  congr 1
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.of_apply, aevalEqSingle, mvPolynomialEqInr_12,
    Matrix.one_apply]
  simp [Pi.single_apply, mvPolynomialNeInr]

private lemma aevalEqZero_165 (c : Fin 3) (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) (k : Fin 9) :
    aeval P (pderiv (.inr (.inr k.succ)) (mvPolynomialInProof_239 c 0)) = 0 := by
  simp [aevalEqSingle, mvPolynomialEqInr_11, mvPolynomialNeInr]

private lemma mvPolynomialEqInr_4 (c : Fin 3) : mvPolynomialInProof_208 c c = .inr 0 := by
  fin_cases c <;> rfl

private lemma mvPolynomialNeInr_2 {c i : Fin 3} (h : i ≠ c) : mvPolynomialInProof_208 c i ≠ .inr 0 := by
  fin_cases c <;> fin_cases i <;> simp_all [mvPolynomialInProof_208]

private lemma aevalEqInr_3 (c : Fin 3) (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) :
    aeval P (pderiv (.inr (.inr 0)) (mvPolynomialInProof_239 c 0)) = 2 * P (.inr (.inr 0)) := by
  rw [aevalEqSingle, mvPolynomialEqInr_11, Finset.sum_eq_single c]
  · rw [mvPolynomialEqInr_4, Pi.single_eq_same, mul_one]
  · intro i _ hi
    simp [mvPolynomialNeInr_2 hi]
  · simp

private lemma mvPolynomialIdentity_548 (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : elimMemMap c x x₀ (mvPolynomialInProof_208 c i) = x i := by
  fin_cases c <;> fin_cases i <;> rfl

private def memMap_2 (c : Fin 3) (x : Fin 3 → ℤ) (a : Fin 2) (j : Fin 3) : ℚ :=
  if j = memMap c a then 1 else if j = c then -(x (memMap c a) : ℚ) / x c else 0

private def elimMemMap_2 (c : Fin 3) (x : Fin 3 → ℤ) (a : Fin 2) : Fin 2 ⊕ Fin 10 → ℚ :=
  Sum.elim (fun t => memMap_2 c x a (memMap c t))
    (Fin.cons (memMap_2 c x a c) fun k => memMap_2 c x a (arithmeticInProof_316 k))

private lemma mvPolynomialEqMemMap (c i : Fin 3) (x : Fin 3 → ℤ) (a : Fin 2) :
    elimMemMap_2 c x a (mvPolynomialInProof_208 c i) = memMap_2 c x a i := by
  fin_cases c <;> fin_cases i <;> rfl

theorem hcHm : EndConditionMvPolynomialCondition_2 := by
  intro c m x x₀ hm hc
  have hc' : (x c : ℚ) ≠ 0 := by exact_mod_cast hc
  refine ⟨elimMemMap_2 c x, ?_, ?_, ?_, ?_⟩
  · have hm' : (x 0 : ℚ) ^ 2 + x 1 ^ 2 + x 2 ^ 2 = m := by
      have h : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = (m : ℤ) := by
        simpa [arithmeticInProof_14, dotProduct, Fin.sum_univ_three] using hm
      have h' : ((x 0 * x 0 + x 1 * x 1 + x 2 * x 2 : ℤ) : ℚ) = ((m : ℤ) : ℚ) := by rw [h]
      push_cast at h'
      linear_combination h'
    intro i
    fin_cases c <;> fin_cases i <;>
      simp [mvPolynomialInProof_239, arithmeticInProof_106, elimMemMap, mvPolynomialInProof_208, memMap] <;> first | linear_combination hm' | ring
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ => ?_]
    · rw [Fin.succAbove_zero, matrixEqOne_98]
      simp only [Matrix.of_apply, aevalEqInr_3, Sum.elim_inr, Fin.val_zero, pow_zero, one_mul, mul_one,
        add_zero]
      exact mul_ne_zero two_ne_zero hc'
    · simp only [Matrix.of_apply, aevalEqZero_165, mul_zero, zero_mul]
  · intro s t
    fin_cases c <;> fin_cases s <;> fin_cases t <;> simp [elimMemMap_2, memMap_2, memMap]
  · intro s i
    show endMvPolynomial_2 _ (elimMemMap_2 c x s) (mvPolynomialInProof_239 c i) = 0
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [mvPolynomialEqInr_11]
      simp only [Sum.elim_inr, mvPolynomialIdentity_548, mvPolynomialEqMemMap]
      fin_cases c <;> fin_cases s <;> simp at hc' <;> simp [memMap_2, memMap, Fin.sum_univ_three] <;>
        field_simp <;> ring
    · rw [mvPolynomialEqInr_12, mvPolynomialEqMemMap]
      simp [elimMemMap_2]

end Arithmetic.IntegerPointCounting.OrderLinearOrderCondition
