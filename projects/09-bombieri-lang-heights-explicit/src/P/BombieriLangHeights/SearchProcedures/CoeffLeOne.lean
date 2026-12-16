import P.BombieriLangHeights.SearchProcedures.IsAdmissible

namespace Arithmetic.SearchHeights

namespace SubmoduleConditionCondition_33

open MvPolynomial Finset

variable {K : Type} [Field K]

theorem mIdentity_63 {m m' : Fin 1 →₀ ℕ} (h : m 0 = m' 0) : m = m' :=
  Finsupp.ext fun i => by rw [Fin.fin_one_eq_zero i]; exact h

theorem sumLeB_5 (v : AbsoluteValue K ℝ) (hna : ∀ x y, v (x + y) ≤ max (v x) (v y))
    {ι : Type} (s : Finset ι) (f : ι → K) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ s, v (f i) ≤ B) :
    v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hna _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem aevalEqSupport_2 (H : MvPolynomial (Fin 1) ℤ) (α : K) :
    aeval (fun _ => α) H = ∑ m ∈ H.support, (H.coeff m : K) * α ^ (m 0) := by
  rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq']
  simp

variable [CharZero K] (H : MvPolynomial (Fin 1) ℤ) (α : K) (oneLeExpExp : aeval (fun _ => α) H = 0)
  {m : Fin 1 →₀ ℕ} (hm : m ∈ H.support) (hmax : ∀ m' ∈ H.support, m' 0 ≤ m 0)
include oneLeExpExp hm hmax

omit [CharZero K] hmax in
theorem leadEqSubmatrix :
    (H.coeff m : K) * α ^ (m 0) = -∑ m' ∈ H.support.erase m, (H.coeff m' : K) * α ^ (m' 0) := by
  rw [aevalEqSupport_2, ← Finset.add_sum_erase _ _ hm] at oneLeExpExp
  exact eq_neg_of_add_eq_zero_left oneLeExpExp

omit oneLeExpExp hm in
theorem ltOfLeOfNeMemOfMemEraseLt {m' : Fin 1 →₀ ℕ} (h : m' ∈ H.support.erase m) : m' 0 < m 0 :=
  lt_of_le_of_ne (hmax m' (Finset.mem_of_mem_erase h)) fun e =>
    Finset.ne_of_mem_erase h (mIdentity_63 e)

theorem finrankBound_5 : 0 < m 0 := by
  by_contra h0
  have hz : ∑ m' ∈ H.support.erase m, (H.coeff m' : K) * α ^ (m' 0) = 0 :=
    Finset.sum_eq_zero fun m' h => absurd (ltOfLeOfNeMemOfMemEraseLt H hmax h) (by omega)
  have := leadEqSubmatrix H α oneLeExpExp hm
  rw [hz, neg_zero, show m 0 = 0 by omega, pow_zero, mul_one, Int.cast_eq_zero] at this
  exact (MvPolynomial.mem_support_iff.1 hm) this

theorem coeffMax (v : AbsoluteValue K ℝ) (hvImpl : ∀ z : ℤ, v z = |(z : ℝ)|) :
    |(H.coeff m : ℝ)| * max (v α) 1 ≤ ∑ m' ∈ H.support, |(H.coeff m' : ℝ)| := by
  have hc : |(H.coeff m : ℝ)| ≤ ∑ m' ∈ H.support, |(H.coeff m' : ℝ)| :=
    Finset.single_le_sum (f := fun m' => |(H.coeff m' : ℝ)|) (fun _ _ => abs_nonneg _) hm
  rcases le_or_gt (v α) 1 with h | h
  · rw [max_eq_right h, mul_one]
    exact hc
  rw [max_eq_left h.le]
  have hpos := finrankBound_5 H α oneLeExpExp hm hmax
  have key : |(H.coeff m : ℝ)| * v α ^ (m 0) ≤
      (∑ m' ∈ H.support, |(H.coeff m' : ℝ)| - |(H.coeff m : ℝ)|) * v α ^ (m 0 - 1) := by
    have e := congrArg v (leadEqSubmatrix H α oneLeExpExp hm)
    rw [map_mul, map_pow, hvImpl, AbsoluteValue.map_neg] at e
    rw [e, ← Finset.sum_erase_eq_sub hm, Finset.sum_mul]
    refine (AbsoluteValue.sum_le v _ _).trans (Finset.sum_le_sum fun m' h' => ?_)
    rw [map_mul, map_pow, hvImpl]
    have := ltOfLeOfNeMemOfMemEraseLt H hmax h'
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.le (by omega)) (abs_nonneg _)
  have hT : 0 < v α ^ (m 0 - 1) := pow_pos (by linarith) _
  have ht : v α ^ (m 0) = v α ^ (m 0 - 1) * v α := by
    rw [← pow_succ]
    congr 1
    omega
  rw [ht] at key
  have := le_of_mul_le_mul_right (calc
    (|(H.coeff m : ℝ)| * v α) * v α ^ (m 0 - 1) = |(H.coeff m : ℝ)| * (v α ^ (m 0 - 1) * v α) := by ring
    _ ≤ _ := key) hT
  linarith [abs_nonneg (H.coeff m : ℝ)]

theorem coeffLeOne_4 (v : AbsoluteValue K ℝ) (hna : ∀ x y, v (x + y) ≤ max (v x) (v y))
    (hvImpl : ∀ z : ℤ, v z ≤ 1) : v (H.coeff m : K) * max (v α) 1 ≤ 1 := by
  rcases le_or_gt (v α) 1 with h | h
  · rw [max_eq_right h, mul_one]
    exact hvImpl _
  rw [max_eq_left h.le]
  have hpos := finrankBound_5 H α oneLeExpExp hm hmax
  have key : v (H.coeff m : K) * v α ^ (m 0) ≤ v α ^ (m 0 - 1) := by
    have e := congrArg v (leadEqSubmatrix H α oneLeExpExp hm)
    rw [map_mul, map_pow, AbsoluteValue.map_neg] at e
    rw [e]
    refine sumLeB_5 v hna _ _ (pow_nonneg (v.nonneg _) _) fun m' h' => ?_
    rw [map_mul, map_pow]
    have := ltOfLeOfNeMemOfMemEraseLt H hmax h'
    calc v (H.coeff m' : K) * v α ^ (m' 0) ≤ 1 * v α ^ (m 0 - 1) :=
          mul_le_mul (hvImpl _) (pow_le_pow_right₀ h.le (by omega)) (pow_nonneg (v.nonneg _) _) zero_le_one
      _ = v α ^ (m 0 - 1) := one_mul _
  have hT : 0 < v α ^ (m 0 - 1) := pow_pos (by linarith) _
  have ht : v α ^ (m 0) = v α ^ (m 0 - 1) * v α := by
    rw [← pow_succ]
    congr 1
    omega
  rw [ht] at key
  exact le_of_mul_le_mul_right (calc
    (v (H.coeff m : K) * v α) * v α ^ (m 0 - 1) = v (H.coeff m : K) * (v α ^ (m 0 - 1) * v α) := by ring
    _ ≤ v α ^ (m 0 - 1) := key
    _ = 1 * v α ^ (m 0 - 1) := (one_mul _).symm) hT

end SubmoduleConditionCondition_33

end Arithmetic.SearchHeights
