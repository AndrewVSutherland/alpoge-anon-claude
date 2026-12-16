import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.AnalyticOrderNatAtCore
import P.ClassFieldTheory.ExplicitFormulaBounds.PowIdentity
import P.ClassFieldTheory.ExplicitFormulaBounds.NormBound
import P.ClassFieldTheory.ExplicitFormulaBounds.IntegralEqMul

namespace DeductionImpl
namespace Core
namespace IsCompactContDiffCondition

open Complex Filter Topology MeasureTheory

private lemma valueEqZero_1429 (c : ℕ → ℂ) (K : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ K * ArithmeticFunction.vonMangoldt n) (n : ℕ) (hn : n ≤ 1) :
    c n = 0 := by
  have h : ArithmeticFunction.vonMangoldt n = 0 := by
    interval_cases n
    · simp
    · exact ArithmeticFunction.vonMangoldt_apply_one
  have h' := hc n
  rw [h, mul_zero] at h'
  exact norm_le_zero_iff.mp h'

private lemma lSeriesLeMax (c : ℕ → ℂ) (K : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ K * ArithmeticFunction.vonMangoldt n) (s : ℂ) (n : ℕ) :
    ‖LSeries.term c s n‖ ≤
      max K 0 * ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with h
  · simp
  · rw [← mul_div_assoc]
    gcongr
    rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact (hc n).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ArithmeticFunction.vonMangoldt_nonneg)

private lemma summableGtLSeries (c : ℕ → ℂ) (K : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ K * ArithmeticFunction.vonMangoldt n) :
    Summable (fun n => ‖LSeries.term c 2 n‖) := by
  have hΛ : Summable
      (fun n => ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖) :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num))
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (lSeriesLeMax c K hc 2) (hΛ.mul_left _)

private lemma lSeriesIdentity (c : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖LSeries.term c (2 + t * I) n‖ = ‖LSeries.term c 2 n‖ := by
  simp [LSeries.norm_term_eq]

private lemma continuousGtLSeries_2 (c : ℕ → ℂ) (n : ℕ) :
    Continuous (fun t : ℝ => LSeries.term c (2 + t * I) n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero]
    exact continuous_const
  · simp only [LSeries.term_of_ne_zero hn]
    refine continuous_const.div
      (Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hn))) (fun t => ?_)
    rw [Ne, Complex.cpow_eq_zero_iff]
    simp [hn]

private lemma continuousGtLSeries (c : ℕ → ℂ) (K : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ K * ArithmeticFunction.vonMangoldt n) :
    Continuous (fun t : ℝ => LSeries c (2 + t * I)) :=
  continuous_tsum (continuousGtLSeries_2 c) (summableGtLSeries c K hc)
    (fun n t => (lSeriesIdentity c n t).le)

private lemma lSeriesBound_2 (c : ℕ → ℂ) (K : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ K * ArithmeticFunction.vonMangoldt n) (t : ℝ) :
    ‖LSeries c (2 + t * I)‖ ≤ ∑' n, ‖LSeries.term c 2 n‖ := by
  have hu := summableGtLSeries c K hc
  have hu' : Summable (fun n => ‖LSeries.term c (2 + t * I) n‖) := by
    simpa only [lSeriesIdentity] using hu
  calc ‖LSeries c (2 + t * I)‖ = ‖∑' n, LSeries.term c (2 + t * I) n‖ := rfl
    _ ≤ ∑' n, ‖LSeries.term c (2 + t * I) n‖ := norm_tsum_le_tsum_norm hu'
    _ = ∑' n, ‖LSeries.term c 2 n‖ := by simp only [lSeriesIdentity]

theorem integrableGtLSeries (c : ℕ → ℂ) (K : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ K * ArithmeticFunction.vonMangoldt n) (x : ℝ) (hx : 2 ≤ x) :
    Integrable (fun t : ℝ => LSeries c (2 + t * I) * coreInProof_7 x (2 + t * I)) :=
  (integrableGtAdd x hx).bdd_mul (continuousGtLSeries c K hc).aestronglyMeasurable
    (Eventually.of_forall (lSeriesBound_2 c K hc))

private lemma valueEqZero_977 (x : ℝ) (hx : 2 ≤ x) (u : ℝ) (hu : x < u) : coreInProof_35 x u = 0 := by
  unfold coreInProof_35
  have h1 : ¬ u ≤ 1 := by linarith
  have h2 : ¬ u ≤ 2 := by linarith
  have h3 : ¬ u ≤ x := by linarith
  simp only [h1, h2, h3, if_false]

private lemma lSeriesEqMul (c : ℕ → ℂ) (K : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ K * ArithmeticFunction.vonMangoldt n) (x : ℝ) (hx : 2 ≤ x) (n : ℕ) :
    ∫ t : ℝ, LSeries.term c (2 + t * I) n * coreInProof_7 x (2 + t * I) =
      2 * Real.pi * (c n * (coreInProof_35 x n : ℂ)) := by
  have hc0 : c 0 = 0 := valueEqZero_1429 c K hc 0 (by norm_num)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hc0]
  · simp_rw [LSeries.term_def₀ hc0, mul_assoc]
    rw [integral_const_mul]
    have h := integralEqMul_3 x hx (n : ℝ) (by exact_mod_cast Nat.pos_of_ne_zero hn)
    push_cast at h
    rw [h]
    ring

theorem lSeriesEqIic (c : ℕ → ℂ) (K : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ K * ArithmeticFunction.vonMangoldt n) (x : ℝ) (hx : 2 ≤ x) :
    ∫ t : ℝ, LSeries c (2 + t * I) * coreInProof_7 x (2 + t * I) =
      2 * Real.pi * ∑ n ∈ Finset.Iic ⌊x⌋₊, c n * ((x : ℂ) - n) := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hu := summableGtLSeries c K hc
  have hF_int : ∀ n : ℕ,
      Integrable (fun t : ℝ => LSeries.term c (2 + t * I) n * coreInProof_7 x (2 + t * I)) := fun n =>
    (integrableGtAdd x hx).bdd_mul (continuousGtLSeries_2 c n).aestronglyMeasurable
      (Eventually.of_forall (fun t => (lSeriesIdentity c n t).le))
  have hF_sum : Summable (fun n : ℕ =>
      ∫ t : ℝ, ‖LSeries.term c (2 + t * I) n * coreInProof_7 x (2 + t * I)‖) := by
    refine (hu.mul_right (∫ t : ℝ, ‖coreInProof_7 x (2 + t * I)‖)).congr (fun n => ?_)
    simp_rw [norm_mul, lSeriesIdentity]
    rw [integral_const_mul]
  have hsum := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hL : (fun t : ℝ => LSeries c (2 + t * I) * coreInProof_7 x (2 + t * I)) =
      fun t : ℝ => ∑' n, LSeries.term c (2 + t * I) n * coreInProof_7 x (2 + t * I) := by
    funext t
    exact (tsum_mul_right).symm
  rw [hL, ← hsum]
  simp_rw [lSeriesEqMul c K hc x hx]
  rw [tsum_mul_left]
  congr 1
  rw [tsum_eq_sum (s := Finset.Iic ⌊x⌋₊)]
  · refine Finset.sum_congr rfl (fun n hn => ?_)
    rcases le_or_gt n 1 with h1 | h1
    · rw [valueEqZero_1429 c K hc n h1, zero_mul, zero_mul]
    · have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp (Finset.mem_Iic.mp hn)
      rw [subIdentity_99 x n h1 hnx]
      push_cast
      ring
  · intro n hn
    have hxn : x < n := (Nat.floor_lt hx0).mp (by simpa using hn)
    rw [valueEqZero_977 x hx n hxn]
    simp

end IsCompactContDiffCondition
end Core
end DeductionImpl
