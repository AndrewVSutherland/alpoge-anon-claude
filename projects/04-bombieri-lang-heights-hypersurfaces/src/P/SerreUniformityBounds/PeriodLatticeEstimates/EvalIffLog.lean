module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.EvalIffLogCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairLatticeTheory

open AbcStatement Real

theorem evalIffLog : EvalIffLogCondition := by
  intro p d M h G W W' I N Y hh hp hM hG hW hI hN hTraceIdentity hIdealEqPosOfNeZero_2 hlowImpl hWe hMulIdentity_14 hupImpl
  set l := evalIff d h p with hl
  have hLogEqLogNatCastNonneg_21 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hdl : 10 ^ 4 * (d * (Real.log p + 1)) ≤ l - 10 ^ 8 := by
    rw [hl]; unfold evalIff
    have : (0 : ℝ) ≤ 10 ^ 4 * d * h := by positivity
    nlinarith
  have hd0Impl : (0 : ℝ) ≤ d * (Real.log p + 1) := by positivity
  have hLogEqLogNonneg_13 : (10 : ℝ) ^ 8 ≤ l := by linarith
  have hAlgebraMapNeZero : (0 : ℝ) < l := by linarith
  have hMr : ((M : ℝ)) ^ 4 ≤ p := by exact_mod_cast hM
  have hp0 : (0 : ℝ) < p := lt_of_le_of_lt (by positivity) hp
  have hI0 : 0 < I := by
    rcases hI.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at hIdealEqPosOfNeZero_2; simp at hIdealEqPosOfNeZero_2; linarith
  have hY0Impl : 0 ≤ Y := by
    by_contra hc
    push Not at hc
    have : Y * N < 0 := mul_neg_of_neg_of_pos hc (by linarith)
    have : (0 : ℝ) ≤ p * I := by positivity
    linarith
  have hSubLeMul : (p : ℝ) ≤ 5 * l * (M : ℝ) ^ 2 * Y := by
    have h1 : (p : ℝ) * I ≤ 5 * l * (M : ℝ) ^ 2 * Y * I := by
      rw [← hTraceIdentity]
      have := mul_le_mul_of_nonneg_left hIdealEqPosOfNeZero_2 hY0Impl
      nlinarith
    exact le_of_mul_le_mul_right h1 hI0
  have hPowEqBy_516 : (p : ℝ) ≤ 25 * l ^ 2 * Y ^ 2 := by
    have h1 : (p : ℝ) * p ≤ (5 * l * (M : ℝ) ^ 2 * Y) ^ 2 := by
      rw [sq]; exact mul_le_mul hSubLeMul hSubLeMul hp0.le (le_trans hp0.le hSubLeMul)
    have h2 : (5 * l * (M : ℝ) ^ 2 * Y) ^ 2 = 25 * l ^ 2 * Y ^ 2 * (M : ℝ) ^ 4 := by ring
    have h3 : 25 * l ^ 2 * Y ^ 2 * (M : ℝ) ^ 4 ≤ 25 * l ^ 2 * Y ^ 2 * p :=
      mul_le_mul_of_nonneg_left hMr (by positivity)
    have h4 : (p : ℝ) * p ≤ 25 * l ^ 2 * Y ^ 2 * p := by linarith
    nlinarith
  have hLe_127 : (2500 : ℝ) * l ^ 4 ≤ l ^ 30 := by
    have h1 : (2500 : ℝ) ≤ l ^ 26 :=
      le_trans (by norm_num) (le_trans hLogEqLogNonneg_13 (le_self_pow₀ (by linarith) (by norm_num)))
    calc (2500 : ℝ) * l ^ 4 ≤ l ^ 26 * l ^ 4 := by
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = l ^ 30 := by ring
  have hMulEqBy_138 : 10 * l ≤ Y := by
    have h1 : (10 * l) ^ 2 < Y ^ 2 := by nlinarith
    exact (lt_of_pow_lt_pow_left₀ 2 hY0Impl h1).le
  have hHahnSeriesIdentity : 1 ≤ Y := by linarith
  have hLogLeSubOneOfPos := hupImpl hHahnSeriesIdentity
  have hByIdentity_475 : 0 < W' := by
    by_contra hc
    push Not at hc
    have : (p : ℝ) * W' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0.le hc
    linarith
  have hLogEqLeTrans_2 : -Real.log W ≤ l / 100 := by
    have := Real.log_le_log (inv_pos.mpr hW) hWe
    rwa [Real.log_inv, Real.log_exp] at this
  have hLogEqBy_194 : Real.log W ≤ Real.log p + Real.log W' := by
    rw [← Real.log_mul hp0.ne' hByIdentity_475.ne']
    exact Real.log_le_log hW hMulIdentity_14
  have hLogLeS_2 : Real.log G ≤ 4 * Real.log 10 - 4 * Real.log W' - π * Y := by
    have h1 := Real.log_le_log hG hLogLeSubOneOfPos
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hLogEqBy_4 : 4 * Real.log (10 : ℝ) ≤ 10 ^ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)
    linarith
  have hLogEqBy_344 : Real.log (7 : ℝ) ≤ 6 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 by norm_num)
    linarith
  have hFinrankEqLeSelfPow : (d : ℝ) * Real.log (7 * p) ≤ 6 * (d * (Real.log p + 1)) := by
    rw [Real.log_mul (by norm_num) hp0.ne']
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  have hLogLeL_2 : Real.log l ≤ l := by
    have := Real.log_le_sub_one_of_pos hAlgebraMapNeZero
    linarith
  have hLogBound_41 : Real.log Y ≤ 99 + Y / 100 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < Y / 100 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 by norm_num)
    linarith
  have hLogEqBy_303 : Real.log (25 : ℝ) ≤ 24 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 25 by norm_num)
    linarith
  have hLogEqLogNonneg_2 : Real.log p ≤ 24 + 2 * l + 2 * (99 + Y / 100) := by
    have h1 := Real.log_le_log hp0 hPowEqBy_516
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hMulEqMulLeMulOfNonnegRight_11 : 3 * Y ≤ π * Y := mul_le_mul_of_nonneg_right Real.pi_gt_three.le hY0Impl
  linarith

end Corollaries.EllipticTranscendence.PeriodPairLatticeTheory
