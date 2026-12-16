module
public import P.SzpiroConjecture.SzpiroFromAbc.CorollariesCondition2
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Corollaries

open AbcStatement Real

private lemma naturalRadicalPos (m : ℕ) : 0 < naturalRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma logBound_579 {n r : ℕ} (hr : 0 < r) (hn : n ≤ 4 * r) :
    log (n : ℝ) ≤ log 4 + log (r : ℝ) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [← Real.log_mul (by norm_num) hr'.ne']
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      linarith)
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn)

private lemma logIdentity_156 (C : ℕ → ℕ) (n : ℕ) :
    log (corollariesInProof_259 C n : ℝ) =
      (3 * (C (4 * n + 5) : ℝ) + 14) * log 3 + 2 * log (12 * (n : ℝ) + 18) := by
  unfold corollariesInProof_259
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  ring

private lemma logBound_85 (n : ℕ) :
    1 < log 3 ∧ log (1152 * π) ≤ 9 * log 2 + 2 * log 3 ∧
      log 2 + 2 * log 3 ≤ log (12 * (n : ℝ) + 18) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  · have h : log (1152 * π) ≤ log ((2 : ℝ) ^ 9 * 3 ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith [Real.pi_le_four])
    have e : log ((2 : ℝ) ^ 9 * 3 ^ 2) = 9 * log 2 + 2 * log 3 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      ring
    rwa [e] at h
  · have h : log ((2 : ℝ) * 3 ^ 2) ≤ log (12 * (n : ℝ) + 18) :=
      Real.log_le_log (by positivity) (by
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith)
    have e : log ((2 : ℝ) * 3 ^ 2) = log 2 + 2 * log 3 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      ring
    rwa [e] at h

theorem castNonnegDivLeOne_2 : CorollariesCondition_217 := by
  intro hH C hC n a b c ha hb hab habc
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hη]
  have hn0Impl : (0 : ℝ) ≤ n := n.cast_nonneg
  have hValuePos_37 : 0 < η := by rw [hη]; positivity
  have hOneBound_22 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    linarith
  obtain ⟨W, hΔ, hminImpl, hN, hc⟩ := hH η hValuePos_37 a b c ha hb hab habc
  have hh := hC (4 * n + 5) W hΔ hminImpl
  have hkeyImpl : (2 + η) * (1 / 2 + 1 / (((4 * n + 5 : ℕ) : ℝ) + 1)) = 1 + η := by
    rw [hη]
    push_cast
    field_simp
    ring
  have hε : η / (6 * (2 + η)) = 1 / (12 * (n : ℝ) + 18) := by
    rw [hη]
    field_simp
    ring
  have hLogIdentity_71 : log (η / (6 * (2 + η))) = -log (12 * (n : ℝ) + 18) := by
    rw [hε, one_div, Real.log_inv]
  rw [hLogIdentity_71, hε] at hc
  have hLogEqLogNonneg_17 : log (8 : ℝ) = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  have hLogEqBy_4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  obtain ⟨realInProof_36, hP, hL⟩ := logBound_85 n
  have hl2Impl := Real.log_two_lt_d9
  have hLogEqLogNonneg := Real.log_two_gt_d9
  have hP0 : 0 ≤ log (1152 * π) :=
    Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have he0 : 0 ≤ 1 / (12 * (n : ℝ) + 18) := by positivity
  have he1 : 1 / (12 * (n : ℝ) + 18) ≤ 1 / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set L := log (12 * (n : ℝ) + 18)
  set intermediateFieldAlgebraicClosure := 1 / 2 * log (1152 * π) + 1 / (12 * (n : ℝ) + 18) / 2 - 1 / 2 - 1 / 2 * -L
    with hcposInProof_5
  have hValueNonneg_128 : 0 ≤ intermediateFieldAlgebraicClosure := by rw [hcposInProof_5]; linarith
  have hAddEqMulLeMulOfNonnegRight_5 : (2 + η) * intermediateFieldAlgebraicClosure ≤ 3 * intermediateFieldAlgebraicClosure := mul_le_mul_of_nonneg_right (by linarith) hValueNonneg_128
  have hAddNonneg_3 : (0 : ℝ) ≤ C (4 * n + 5) := (C (4 * n + 5)).cast_nonneg
  have hCm : (2 + η) * (C (4 * n + 5) : ℝ) ≤ 3 * (C (4 * n + 5) : ℝ) * log 3 := by
    nlinarith
  have h1 : (2 + η) * faltingsHeightInt W ≤
      (1 + η) * log (corollariesInProof_3 W : ℝ) + (2 + η) * (C (4 * n + 5) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hh (by linarith : (0 : ℝ) ≤ 2 + η)
    rw [mul_add, ← mul_assoc, hkeyImpl] at this
    exact this
  have hLogBound_38 := logBound_579 (naturalRadicalPos (a * b * c)) hN
  have h2 : (1 + η) * log (corollariesInProof_3 W : ℝ) ≤
      (1 + η) * (log 4 + log (naturalRadical (a * b * c) : ℝ)) :=
    mul_le_mul_of_nonneg_left hLogBound_38 (by linarith)
  have h4 : (1 + η) * log (4 : ℝ) ≤ 2 * log 4 :=
    mul_le_mul_of_nonneg_right (by linarith) (by rw [hLogEqBy_4]; linarith)
  have hradImpl : (0 : ℝ) < naturalRadical (a * b * c) := by exact_mod_cast naturalRadicalPos _
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hK : (0 : ℝ) < (corollariesInProof_259 C n : ℝ) := by
    unfold corollariesInProof_259
    positivity
  have hmainImpl : log (c : ℝ) ≤ log (corollariesInProof_259 C n : ℝ) +
      log (naturalRadical (a * b * c) : ℝ) * (1 + η) := by
    rw [logIdentity_156]
    nlinarith
  rw [Real.rpow_def_of_pos hradImpl]
  calc (c : ℝ) = exp (log c) := (Real.exp_log hcpos).symm
    _ ≤ exp (log (corollariesInProof_259 C n : ℝ) + log (naturalRadical (a * b * c) : ℝ) * (1 + η)) :=
      Real.exp_le_exp.mpr hmainImpl
    _ = (corollariesInProof_259 C n : ℝ) * exp (log (naturalRadical (a * b * c) : ℝ) * (1 + η)) := by
      rw [Real.exp_add, Real.exp_log hK]

end Corollaries
