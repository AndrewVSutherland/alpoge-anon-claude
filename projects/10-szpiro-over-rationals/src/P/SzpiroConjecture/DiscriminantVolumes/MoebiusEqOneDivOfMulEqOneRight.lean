module

public import P.SzpiroConjecture.DiscriminantVolumes.CorollariesCondition
import Mathlib.NumberTheory.LSeries.Dirichlet

public section

namespace Corollaries.ConductorCountBounds

open ArithmeticFunction

private noncomputable def moebiusInProof (n : ℕ) : ℝ := (moebius n : ℝ) / (n : ℝ) ^ 10

private lemma lSeriesEqSum : LSeries 1 10 = ((∑' n : ℕ, 1 / (n : ℝ) ^ 10 : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn]
    push_cast
    simp

private lemma lSeriesEqMoebius :
    LSeries (fun n => (moebius n : ℂ)) 10 = ((∑' n, moebiusInProof n : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [moebiusInProof]
  · rw [LSeries.term_of_ne_zero hn, moebiusInProof]
    push_cast
    simp

private lemma sumIdentity_808 : ∑' n : ℕ, 1 / (n : ℝ) ^ 10 = corollariesInProof_44 := by
  rw [(Real.summable_one_div_nat_pow.2 (by norm_num)).tsum_eq_zero_add, corollariesInProof_44]
  simp

private lemma moebiusEqOne : corollariesInProof_44 * ∑' n, moebiusInProof n = 1 := by
  have h := LSeries_one_mul_Lseries_moebius (s := 10) (by norm_num)
  rw [lSeriesEqSum, lSeriesEqMoebius, sumIdentity_808] at h
  exact_mod_cast h


private lemma moebiusLePow (n : ℕ) : |moebiusInProof n| ≤ 1 / (n : ℝ) ^ 10 := by
  rw [moebiusInProof, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 10)]
  gcongr
  exact_mod_cast abs_moebius_le_one

private lemma summableMoebius : Summable moebiusInProof :=
  (Real.summable_one_div_nat_pow.2 (by norm_num)).of_norm_bounded moebiusLePow

private lemma powBoundInProof_1286 {e : ℝ} (he : 0 < e) :
    1 / (e + 1) ^ 10 ≤ 1 / e ^ 9 - 1 / (e + 1) ^ 9 := by
  have key : e ^ 9 * (e + 2) ≤ (e + 1) ^ 10 := by
    have : (e + 1) ^ 10 = e ^ 9 * (e + 2) + (8 * e ^ 9 + 45 * e ^ 8 + 120 * e ^ 7 + 210 * e ^ 6 +
        252 * e ^ 5 + 210 * e ^ 4 + 120 * e ^ 3 + 45 * e ^ 2 + 10 * e + 1) := by ring
    rw [this]
    exact le_add_of_nonneg_right (by positivity)
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [pow_pos he 9, pow_pos (by linarith : (0 : ℝ) < e + 1) 9]

private lemma rangeLePow_39 {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    ∑ k ∈ Finset.range N, 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 10 ≤ 1 / (M : ℝ) ^ 9 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  calc ∑ k ∈ Finset.range N, 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 10
      ≤ ∑ k ∈ Finset.range N, (1 / ((M : ℝ) + k) ^ 9 - 1 / ((M : ℝ) + (k + 1 : ℕ)) ^ 9) := by
        refine Finset.sum_le_sum fun k _ => ?_
        push_cast
        rw [show (k : ℝ) + (M + 1) = M + k + 1 by ring, show (M : ℝ) + (k + 1) = M + k + 1 by ring]
        exact powBoundInProof_1286 (by positivity)
    _ = 1 / (M : ℝ) ^ 9 - 1 / ((M : ℝ) + N) ^ 9 := by
        rw [Finset.sum_range_sub' (fun k : ℕ => 1 / ((M : ℝ) + k) ^ 9)]
        simp
    _ ≤ 1 / (M : ℝ) ^ 9 := sub_le_self _ (by positivity)

private lemma moebiusSummable {M : ℕ} (hM : 1 ≤ M) :
    |∑' k, moebiusInProof (k + (M + 1))| ≤ 1 / (M : ℝ) ^ 9 := by
  have hb : Summable fun k : ℕ => 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 10 :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 10) (M + 1)).2
      (Real.summable_one_div_nat_pow.2 (by norm_num))
  have ha : Summable fun k => moebiusInProof (k + (M + 1)) :=
    (summable_nat_add_iff (f := moebiusInProof) (M + 1)).2 summableMoebius
  have hbMImpl : ∑' k : ℕ, 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 10 ≤ 1 / (M : ℝ) ^ 9 :=
    Real.tsum_le_of_sum_range_le (fun _ => by positivity) (rangeLePow_39 hM)
  have hab (k : ℕ) := abs_le.1 (moebiusLePow (k + (M + 1)))
  rw [abs_le]
  constructor
  · have := hb.neg.tsum_le_tsum (fun k => (hab k).1) ha
    rw [tsum_neg] at this
    linarith
  · linarith [ha.tsum_le_tsum (fun k => (hab k).2) hb]

theorem moebiusEqOneDivOfMulEqOneRight : IccArithmeticFunctionCondition_3 := by
  intro M hM
  have hS : 1 / corollariesInProof_44 = ∑' n, moebiusInProof n :=
    (eq_one_div_of_mul_eq_one_right moebiusEqOne).symm
  have hsplit := summableMoebius.sum_add_tsum_nat_add (M + 1)
  have hIccEqIco : ∑ d ∈ Finset.Icc 1 M, (moebius d : ℝ) / (d : ℝ) ^ 10 =
      ∑ d ∈ Finset.range (M + 1), moebiusInProof d := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M)]
    simp [moebiusInProof]
    rfl
  rw [hIccEqIco, hS, ← hsplit, sub_add_cancel_left, abs_neg]
  exact moebiusSummable hM

end Corollaries.ConductorCountBounds
