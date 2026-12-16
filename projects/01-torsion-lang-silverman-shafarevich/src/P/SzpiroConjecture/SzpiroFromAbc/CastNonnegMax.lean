module
public import P.SzpiroConjecture.SzpiroFromAbc.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real

private lemma naturalInequalityAt {ε K K' : ℝ} (h : NaturalInequalityAt ε K) (hK : K ≤ K') : NaturalInequalityAt ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma valuePos_68 (W : WeierstrassCurve ℤ) : 0 < (corollariesInProof_3 W : ℝ) := by
  unfold corollariesInProof_3 natAbsPrimeFactors
  exact_mod_cast Finset.prod_pos fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    split_ifs <;> positivity

private lemma logStrictBound_5 : log 6 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]
  nlinarith

private lemma logIdentity_208 (m : ℕ) (k L : ℝ) :
    (k + (1 + 1 / (3 * (m : ℝ) + 8)) * (log 36 + L)) / (2 * (1 - 5 * (1 / (3 * (m : ℝ) + 8)))) =
      (3 * m + 8) / (6 * m + 6) * k + (1 / 2 + 1 / ((m : ℝ) + 1)) * (log 36 + L) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h8Impl : (3 * (m : ℝ) + 8) ≠ 0 := by positivity
  have h6Impl : (6 * (m : ℝ) + 6) ≠ 0 := by positivity
  have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hden : 2 * (1 - 5 * (1 / (3 * (m : ℝ) + 8))) = (6 * m + 6) / (3 * m + 8) := by
    field_simp
    ring
  rw [hden]
  field_simp
  ring

theorem castNonnegMax : CorollariesCondition_96 := by
  intro isIntegralInProof_181 K hK m W hΔ hminImpl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn : ((corollariesInProof_35 m : ℕ) : ℝ) + 1 = 3 * m + 8 := by
    simp only [corollariesInProof_35]
    push_cast
    ring
  set K' : ℝ := max ((K (corollariesInProof_35 m) : ℕ) : ℝ) 1 with hK'
  have hK1 : 1 ≤ K' := le_max_right _ _
  have hnatImpl : NaturalInequalityAt (1 / (3 * (m : ℝ) + 8)) K' := by
    rw [← hn]
    exact naturalInequalityAt (hK (corollariesInProof_35 m)) (le_max_left _ _)
  have hε0 : 0 < 1 / (3 * (m : ℝ) + 8) := by positivity
  have hLtInProof_11 : 1 / (3 * (m : ℝ) + 8) < 1 / 5 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h := isIntegralInProof_181 _ K' hε0 hLtInProof_11 hK1 hnatImpl W hΔ hminImpl
  have hN := valuePos_68 W
  rw [Real.log_mul (by norm_num) hN.ne', logIdentity_208] at h
  have hC : ((maxInProof_27 K m : ℕ) : ℝ) = 2 * K' + 8 := by
    simp only [maxInProof_27, hK']
    push_cast
    ring
  rw [hC]
  have hLogLePow_17 := logStrictBound_5
  have pointsInProof_13 : log 36 = 2 * log 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hLogEqLogPos_11 : 0 < log 6 := Real.log_pos (by norm_num)
  have hk0Impl : 0 ≤ log K' := Real.log_nonneg hK1
  have hKBound : log K' ≤ K' - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have ha0 : 0 ≤ (3 * (m : ℝ) + 8) / (6 * m + 6) := by positivity
  have ha : (3 * (m : ℝ) + 8) / (6 * m + 6) ≤ 4 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hValueNonneg : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
  have hδ : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hak : (3 * (m : ℝ) + 8) / (6 * m + 6) * log K' ≤ 4 / 3 * log K' :=
    mul_le_mul_of_nonneg_right ha hk0Impl
  have hLogIdentity_388 : (1 / 2 + 1 / ((m : ℝ) + 1)) * log 36 ≤ 3 / 2 * log 36 :=
    mul_le_mul_of_nonneg_right (by linarith) (by rw [pointsInProof_13]; linarith)
  nlinarith
