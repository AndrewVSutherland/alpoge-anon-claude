module
public import P.EffectiveVojtaInequality.SumProductEstimates.AffineHeight
public import P.EffectiveVojtaInequality.SumProductEstimates.UnfoldMatrixGt

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.DivLtDivOfPosLeftNatAbsEqNatAbsIffTheory
open Finset Real
open scoped Classical

variable {Ω : Type}

theorem natAbsLeSub (s : Finset ℤ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ∑ j ∈ s, r ^ j.natAbs ≤ 2 / (1 - r) := by
  have hExpIdentity_4 : ∀ t : Finset ℕ, ∑ n ∈ t, r ^ n ≤ 1 / (1 - r) := by
    intro t
    rw [one_div, ← tsum_geometric_of_lt_one h0 h1]
    exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum t fun n _ => pow_nonneg h0 n
  have nonnegativeLeMax : ∀ t : Finset ℤ, (∀ j ∈ t, 0 ≤ j) ∨ (∀ j ∈ t, j < 0) →
      ∑ j ∈ t, r ^ j.natAbs ≤ 1 / (1 - r) := by
    intro t ht
    have hinj : ∀ x ∈ t, ∀ y ∈ t, x.natAbs = y.natAbs → x = y := by
      intro x hx y hy hxy
      rcases Int.natAbs_eq_natAbs_iff.1 hxy with h | h
      · exact h
      · rcases ht with ht | ht
        · have := ht x hx; have := ht y hy; omega
        · have := ht x hx; have := ht y hy; omega
    rw [← sum_image hinj]
    exact hExpIdentity_4 _
  rw [← sum_filter_add_sum_filter_not s (fun j => 0 ≤ j)]
  have h2 : (2 : ℝ) / (1 - r) = 1 / (1 - r) + 1 / (1 - r) := by ring
  rw [h2]
  refine add_le_add (nonnegativeLeMax _ (Or.inl fun j hj => (mem_filter.1 hj).2)) (nonnegativeLeMax _ (Or.inr fun j hj => ?_))
  exact lt_of_not_ge (mem_filter.1 hj).2

theorem negMulLogLeLog_3 (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) : negMulLog p ≤ -p * Real.log q + (q - p) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [hq.le]
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at h
  have h' : p * (Real.log q - Real.log p) ≤ p * (q / p - 1) := mul_le_mul_of_nonneg_left h hp.le
  have hqp : p * (q / p - 1) = q - p := by field_simp
  rw [negMulLog]
  nlinarith [h', hqp]

theorem suppIdentity_17 (μ : matrixInProof_18 Ω) (J : Ω → ℤ) (f : ℤ → ℝ) :
    μ.suppInProof_3 (fun ω => f (J ω)) = ∑ j ∈ μ.supp.image J, (μ.arithmeticOrder fun ω => J ω = j) * f j := by
  unfold matrixInProof_18.suppInProof_3 matrixInProof_18.arithmeticOrder
  rw [← sum_fiberwise_of_maps_to (g := J) (t := μ.supp.image J) fun ω hω => mem_image_of_mem J hω]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  refine sum_congr (by ext; simp) fun ω hω => ?_
  simp only [mem_filter] at hω
  simp only [hω.2]

theorem oneLeTrace (μ : matrixInProof_18 Ω) (J : Ω → ℤ) (hμ : μ.SuppCondition) :
    μ.existsNeZeroInjective J ≤ 3 + Real.log (1 + μ.suppInProof_3 fun ω => |(J ω : ℝ)|) := by
  set M := μ.suppInProof_3 fun ω => |(J ω : ℝ)| with hM
  have hM0Impl : 0 ≤ M := sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (abs_nonneg _)
  set r : ℝ := (M + 1) / (M + 2) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; linarith
  set q : ℤ → ℝ := fun j => r ^ j.natAbs / (2 * (M + 2)) with hq
  have hCastPosIdentity : ∀ j, 0 < q j := fun j => by positivity
  set s := μ.supp.image J
  set p : ℤ → ℝ := fun j => μ.arithmeticOrder fun ω => J ω = j with hp
  have hp0 : ∀ j, 0 ≤ p j := fun j => sum_nonneg fun ω _ => hμ.1 ω
  have he1 : μ.suppInProof_3 (fun _ => (1 : ℝ)) = 1 := by
    simp only [matrixInProof_18.suppInProof_3, mul_one]
    exact hμ.2
  have hRadicalEqBy : ∑ j ∈ s, p j = 1 := by
    rw [← he1, suppIdentity_17 μ J (fun _ => 1)]
    simp only [mul_one]
    rfl
  have hSumEqBy_7 : ∑ j ∈ s, q j ≤ 1 := by
    rw [hq, ← sum_div, div_le_one (by positivity)]
    have := natAbsLeSub s hr0.le hr1
    have h1r : 1 - r = 1 / (M + 2) := by rw [hr]; field_simp; ring
    rw [h1r] at this
    calc ∑ j ∈ s, r ^ j.natAbs ≤ 2 / (1 / (M + 2)) := this
      _ = 2 * (M + 2) := by field_simp
  have logInProof_150 : ∀ j, -Real.log (q j) = Real.log (2 * (M + 2)) + |(j : ℝ)| * Real.log (1 / r) := by
    intro j
    rw [hq]
    dsimp only
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, one_div, Real.log_inv,
      Nat.cast_natAbs, Int.cast_abs]
    ring
  have hLogEqBy_249 : μ.existsNeZeroInjective J ≤ ∑ j ∈ s, p j * (-Real.log (q j)) := by
    rw [SndSwapFstSwapTheory.negMulLogIdentity_2 μ J (s := s) fun x hx => by simpa [s] using hx]
    calc ∑ j ∈ s, negMulLog (p j) ≤ ∑ j ∈ s, (-p j * Real.log (q j) + (q j - p j)) :=
          sum_le_sum fun j _ => negMulLogLeLog_3 _ _ (hp0 j) (hCastPosIdentity j)
      _ = ∑ j ∈ s, p j * (-Real.log (q j)) + (∑ j ∈ s, q j - ∑ j ∈ s, p j) := by
          rw [sum_add_distrib, sum_sub_distrib]
          congr 1
          exact sum_congr rfl fun j _ => by ring
      _ ≤ _ := by linarith
  have spanUniv_33 : ∑ j ∈ s, p j * (-Real.log (q j)) = Real.log (2 * (M + 2)) + M * Real.log (1 / r) := by
    simp only [logInProof_150, mul_add, sum_add_distrib, ← sum_mul, hRadicalEqBy, one_mul]
    congr 1
    rw [hM, suppIdentity_17 μ J (fun j => |(j : ℝ)|), sum_mul]
    exact sum_congr rfl fun j _ => by ring
  have hLogEqBy_211 : Real.log (1 / r) ≤ 1 / (M + 1) := by
    have : 1 / r = (M + 2) / (M + 1) := by rw [hr]; field_simp
    rw [this]
    have := Real.log_le_sub_one_of_pos (show 0 < (M + 2) / (M + 1) by positivity)
    have h' : (M + 2) / (M + 1) - 1 = 1 / (M + 1) := by field_simp; ring
    linarith
  have hLogEqBy_308 : M * Real.log (1 / r) ≤ 1 := by
    calc M * Real.log (1 / r) ≤ M * (1 / (M + 1)) := mul_le_mul_of_nonneg_left hLogEqBy_211 hM0Impl
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
  have hLogIdentity_3 : Real.log (2 * (M + 2)) ≤ 2 + Real.log (1 + M) := by
    have h4 : 2 * (M + 2) ≤ 4 * (1 + M) := by linarith
    have := Real.log_le_log (by positivity) h4
    have e4 : Real.log (4 * (1 + M)) = Real.log 4 + Real.log (1 + M) :=
      Real.log_mul (by norm_num) (by positivity)
    have hltInProof : Real.log 4 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / Real.exp 1 by positivity)
      rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at this
      have he : (2.7 : ℝ) < Real.exp 1 := by
        have := Real.exp_one_gt_d9; linarith
      have : 4 / Real.exp 1 < 4 / 2.7 := div_lt_div_of_pos_left (by norm_num) (by norm_num) he
      linarith
    linarith
  linarith [hLogEqBy_249, spanUniv_33]

end Corollaries.SumProduct.DivLtDivOfPosLeftNatAbsEqNatAbsIffTheory
