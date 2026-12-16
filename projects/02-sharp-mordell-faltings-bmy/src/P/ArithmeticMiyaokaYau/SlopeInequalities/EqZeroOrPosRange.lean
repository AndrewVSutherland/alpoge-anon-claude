import P.ArithmeticMiyaokaYau.SlopeInequalities.FormInfFinDimData

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module FunctionFieldCurves NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

theorem powBoundInProof_1887 (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (p : ℕ → AlgebraicClosureCarrier) (n : ℕ) (t : ℝ)
    (hp : ∀ i < n, v (p (i + 1)) ≤ t ^ (i + 1)) (k : ℕ) (hk1Impl : 1 ≤ k) (hknImpl : k ≤ n) :
    v (p k) ≤ t ^ k := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  exact hp i (by omega)

theorem factorialBound_39 (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (hvImpl : IsNonarchimedean v) {a b : ℕ}
    (hab : a ≤ b) : v (b.factorial : AlgebraicClosureCarrier) ≤ v (a.factorial : AlgebraicClosureCarrier) := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hab
  have h1 : v (c : AlgebraicClosureCarrier) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hvImpl
  rw [hc, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (v.nonneg _) h1

theorem powBoundInProof_1288 (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (e p : ℕ → AlgebraicClosureCarrier) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (he0 : e 0 = 1) (hN : ∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * p (j - i))
    (hp : ∀ i < n, v (p (i + 1)) ≤ t ^ (i + 1)) (hvImpl : ∀ j : ℕ, v j = j) :
    ∀ j ≤ n, v (e j) ≤ t ^ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjn
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [he0]
    · have hsum : (j : ℝ) * v (e j) ≤ ∑ _i ∈ Finset.range j, t ^ j := by
        rw [← hvImpl j, ← map_mul, hN j, AbsoluteValue.map_neg]
        refine (v.sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        have hi' := Finset.mem_range.mp hi
        rw [map_mul]
        calc v (e i) * v (p (j - i)) ≤ t ^ i * t ^ (j - i) :=
              mul_le_mul (ih i hi' (by omega)) (powBoundInProof_1887 v p n t hp _ (by omega) (by omega))
                (v.nonneg _) (pow_nonneg ht _)
          _ = t ^ j := by rw [← pow_add]; congr 1; omega
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hjposImpl : (0 : ℝ) < j := by exact_mod_cast hj
      exact le_of_mul_le_mul_left hsum hjposImpl

theorem factorialLePow_35 (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (e p : ℕ → AlgebraicClosureCarrier) (n : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (he0 : e 0 = 1)
    (hN : ∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * p (j - i))
    (hp : ∀ i < n, v (p (i + 1)) ≤ t ^ (i + 1)) (hvImpl : IsNonarchimedean v) :
    ∀ j ≤ n, v (j.factorial : AlgebraicClosureCarrier) * v (e j) ≤ t ^ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjn
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [he0]
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      obtain ⟨i, hi, hle⟩ := hvImpl.finset_image_add_of_nonempty
        (fun i => e i * p (k + 1 - i)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k))
      have hi' := Finset.mem_range.mp hi
      have h1 : v ((k + 1 : ℕ) : AlgebraicClosureCarrier) * v (e (k + 1)) ≤ v (e i) * v (p (k + 1 - i)) := by
        have h2 : v (((k + 1 : ℕ) : AlgebraicClosureCarrier) * e (k + 1)) =
            v (∑ i ∈ Finset.range (k + 1), e i * p (k + 1 - i)) := by
          rw [hN, AbsoluteValue.map_neg]
        rw [map_mul] at h2
        rw [h2, ← map_mul]
        exact hle
      have hf : v (k.factorial : AlgebraicClosureCarrier) ≤ v (i.factorial : AlgebraicClosureCarrier) :=
        factorialBound_39 v hvImpl (by omega)
      calc v ((k + 1).factorial : AlgebraicClosureCarrier) * v (e (k + 1))
          = v (k.factorial : AlgebraicClosureCarrier) * (v ((k + 1 : ℕ) : AlgebraicClosureCarrier) * v (e (k + 1))) := by
            rw [Nat.factorial_succ, Nat.cast_mul, map_mul]; ring
        _ ≤ v (k.factorial : AlgebraicClosureCarrier) * (v (e i) * v (p (k + 1 - i))) :=
            mul_le_mul_of_nonneg_left h1 (v.nonneg _)
        _ ≤ v (i.factorial : AlgebraicClosureCarrier) * v (e i) * v (p (k + 1 - i)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hf (v.nonneg _)) (v.nonneg _)
        _ ≤ t ^ i * t ^ (k + 1 - i) :=
            mul_le_mul (ih i (by omega) (by omega))
              (powBoundInProof_1887 v p n t hp _ (by omega) (by omega))
              (v.nonneg _) (pow_nonneg ht _)
        _ = t ^ (k + 1) := by rw [← pow_add]; congr 1; omega

theorem eqZeroOrPosRange : ArithmeticCondition_215 := by
  intro v e p n z t ht he0 hN oneLeExpExp hp
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp [he0] at oneLeExpExp
    · exact h
  have hS : z ^ n = -∑ j ∈ Finset.range n, e (j + 1) * z ^ (n - (j + 1)) := by
    rw [Finset.sum_range_succ', he0, Nat.sub_zero, one_mul] at oneLeExpExp
    linear_combination oneLeExpExp
  have hw : v z ^ n = v (∑ j ∈ Finset.range n, e (j + 1) * z ^ (n - (j + 1))) := by
    rw [← map_pow, hS, AbsoluteValue.map_neg]
  have hsplit : ∀ j < n, v z ^ n = v z ^ (j + 1) * v z ^ (n - (j + 1)) := fun j hj => by
    rw [← pow_add]; congr 1; omega
  refine ⟨fun hvImpl => ?_, fun hna => ?_⟩
  · have hb := powBoundInProof_1288 v e p n t ht he0 hN hp hvImpl
    by_contra hlt
    rw [not_le] at hlt
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have htwImpl : t ≤ v z := le_trans (le_mul_of_one_le_left ht hn1) hlt.le
    have hPosIffNeZeroIdentity : 0 < v z := lt_of_le_of_lt (by positivity) hlt
    have hle : v z ^ n ≤ n * t * v z ^ (n - 1) := by
      rw [hw]
      refine (v.sum_le _ _).trans ?_
      calc ∑ j ∈ Finset.range n, v (e (j + 1) * z ^ (n - (j + 1)))
          ≤ ∑ _j ∈ Finset.range n, t * v z ^ (n - 1) := Finset.sum_le_sum fun j hj => by
            have hj' := Finset.mem_range.mp hj
            rw [map_mul, map_pow]
            calc v (e (j + 1)) * v z ^ (n - (j + 1)) ≤ t ^ (j + 1) * v z ^ (n - (j + 1)) :=
                  mul_le_mul_of_nonneg_right (hb _ (by omega)) (by positivity)
              _ = t * (t ^ j * v z ^ (n - (j + 1))) := by ring
              _ ≤ t * (v z ^ j * v z ^ (n - (j + 1))) := by gcongr
              _ = t * v z ^ (n - 1) := by rw [← pow_add]; congr 2; omega
        _ = n * t * v z ^ (n - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hsucc : v z ^ n = v z * v z ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hsucc] at hle
    have := le_of_mul_le_mul_right hle (pow_pos hPosIffNeZeroIdentity _)
    linarith
  · have hb := factorialLePow_35 v e p n t ht he0 hN hp hna
    by_contra hlt
    rw [not_le] at hlt
    have ha1Impl : v (n.factorial : AlgebraicClosureCarrier) ≤ 1 :=
      IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
    have hpos : 0 < v (n.factorial : AlgebraicClosureCarrier) * v z := lt_of_le_of_lt ht hlt
    have hBMembershipEqLtOfLtOfLe : 0 < v (n.factorial : AlgebraicClosureCarrier) := by
      rcases (v.nonneg (n.factorial : AlgebraicClosureCarrier)).lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
    have hPosIffNeZeroIdentity : 0 < v z := by
      rcases (v.nonneg z).lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at hpos; exact absurd hpos (lt_irrefl 0)
    obtain ⟨j, hj, hle⟩ := hna.finset_image_add_of_nonempty
      (fun j => e (j + 1) * z ^ (n - (j + 1))) (Finset.nonempty_range_iff.mpr hn.ne')
    have hj' := Finset.mem_range.mp hj
    rw [← hw, map_mul, map_pow] at hle
    have hf : v (n.factorial : AlgebraicClosureCarrier) ≤ v ((j + 1).factorial : AlgebraicClosureCarrier) :=
      factorialBound_39 v hna (by omega)
    have hAevalEqPow : 0 < v z ^ (n - (j + 1)) := pow_pos hPosIffNeZeroIdentity _
    have key : v (n.factorial : AlgebraicClosureCarrier) * v z ^ n < v (n.factorial : AlgebraicClosureCarrier) * v z ^ n := by
      calc v (n.factorial : AlgebraicClosureCarrier) * v z ^ n
          ≤ v (n.factorial : AlgebraicClosureCarrier) * (v (e (j + 1)) * v z ^ (n - (j + 1))) :=
            mul_le_mul_of_nonneg_left hle hBMembershipEqLtOfLtOfLe.le
        _ ≤ v ((j + 1).factorial : AlgebraicClosureCarrier) * v (e (j + 1)) * v z ^ (n - (j + 1)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hf (v.nonneg _)) hAevalEqPow.le
        _ ≤ t ^ (j + 1) * v z ^ (n - (j + 1)) :=
            mul_le_mul_of_nonneg_right (hb _ (by omega)) hAevalEqPow.le
        _ < (v (n.factorial : AlgebraicClosureCarrier) * v z) ^ (j + 1) * v z ^ (n - (j + 1)) :=
            mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt ht (by omega)) hAevalEqPow
        _ = v (n.factorial : AlgebraicClosureCarrier) ^ (j + 1) * v z ^ n := by
            rw [mul_pow, mul_assoc, ← hsplit j hj']
        _ ≤ v (n.factorial : AlgebraicClosureCarrier) * v z ^ n :=
            mul_le_mul_of_nonneg_right (pow_le_of_le_one hBMembershipEqLtOfLtOfLe.le ha1Impl (by omega))
              (pow_nonneg (v.nonneg _) _)
    exact lt_irrefl _ key

end Arithmetic.Parshin.PluricanonicalDegree
