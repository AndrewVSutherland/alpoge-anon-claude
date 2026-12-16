import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticOrderOneCentersIsolated

namespace Arithmetic.TangentFormHeights.OrderOneCentersIsolated

private theorem logLeAdd_28 (r n : ℕ) : Real.log (inlInr_15 r n) ≤ r * ((natDegreeSupport r n : ℝ) + 1) := by
  have h0 : (0 : ℝ) < (natDegreeSupport r n : ℝ) + 1 := by positivity
  have h1 := Real.log_le_sub_one_of_pos h0
  unfold inlInr_15
  push_cast
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg r)

private theorem logLeAdd_36 (r n : ℕ) (hn : 1 ≤ n) (hr : r + 1 ≤ n) :
    Real.log (((n + 1) ^ r * arithmeticOrderOneCentersIsolated_2 n : ℕ) : ℝ) ≤ 2 * n * (n + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr' : (r : ℝ) + 1 ≤ n := by exact_mod_cast hr
  have ha := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by positivity)
  have hb := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by positivity)
  have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  unfold arithmeticOrderOneCentersIsolated_2
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

theorem inlInrOneLePow : LogInlInrCondition := by
  intro r n hn hr
  have hR : (1 : ℝ) ≤ inlInr_15 r n := by
    exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hK : (1 : ℝ) ≤ (((n + 1) ^ r * arithmeticOrderOneCentersIsolated_2 n : ℕ) : ℝ) := by
    have : 1 ≤ (n + 1) ^ r * arithmeticOrderOneCentersIsolated_2 n :=
      Nat.one_le_iff_ne_zero.mpr (by unfold arithmeticOrderOneCentersIsolated_2; positivity)
    exact_mod_cast this
  have logInProof_159 := logLeAdd_28 r n
  have hValueNonneg_38 := logLeAdd_36 r n hn hr
  have hLogLePow_15 : 0 ≤ Real.log (inlInr_15 r n) := Real.log_nonneg hR
  unfold inlInr_51
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  set K : ℝ := (((n + 1) ^ r * arithmeticOrderOneCentersIsolated_2 n : ℕ) : ℝ)
  have h1 : (inlInr_15 r n : ℝ) * Real.log (inlInr_15 r n) ≤ inlInr_15 r n * (r * ((natDegreeSupport r n : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left logInProof_159 (by positivity)
  have h2 : ((r * arithmeticOrderOneCentersIsolated r n * inlInr_15 r n : ℕ) : ℝ) * Real.log K ≤
      ((r * arithmeticOrderOneCentersIsolated r n * inlInr_15 r n : ℕ) : ℝ) * (2 * n * (n + 1)) :=
    mul_le_mul_of_nonneg_left hValueNonneg_38 (by positivity)
  push_cast at h1 h2 ⊢
  linarith

end Arithmetic.TangentFormHeights.OrderOneCentersIsolated
