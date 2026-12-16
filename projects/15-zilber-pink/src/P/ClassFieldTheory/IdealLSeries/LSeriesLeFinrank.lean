import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.IdealLSeries.MvPolynomial
import P.ClassFieldTheory.IdealLSeries.CoeffEqOne
import P.ClassFieldTheory.IdealLSeries.LSeriesLeOne
import P.ClassFieldTheory.IdealLSeries.AckMembershipIdentity
import P.ClassFieldTheory.IdealLSeries.DivisorsEqCoeff
import P.ClassFieldTheory.IdealLSeries.LSeriesEqExp

namespace DeductionImpl

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace NumberFieldToFunIdealModulusData

variable {K : Type*} [Field K] [NumberField K]

private theorem lSeriesBound (d : ℝ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (s : ℂ) (n : ℕ) :
    ‖LSeries.term f s n‖ ≤ d * ‖LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with hn
  · simp
  · rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_div_assoc']
    exact div_le_div_of_nonneg_right (hf n) (by positivity)

private theorem summableLSeries (d : ℝ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n ↦ ‖LSeries.term f s n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (lSeriesBound d f hf s)
    ((ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm.mul_left d)

private theorem lSeriesLeArithmeticFunction (d : ℝ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (s : ℂ) (hs : 1 < s.re) :
    ‖LSeries f s‖ ≤ d * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
  have h1 := summableLSeries d f hf s hs
  have h2 := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
  calc ‖LSeries f s‖ ≤ ∑' n, ‖LSeries.term f s n‖ := by
        unfold LSeries; exact norm_tsum_le_tsum_norm h1
    _ ≤ ∑' n, d * ‖LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ :=
        Summable.tsum_le_tsum (lSeriesBound d f hf s) h1 (h2.mul_left d)
    _ = d * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
        rw [tsum_mul_left]
        congr 1
        refine tsum_congr fun n ↦ ?_
        rw [LSeries.norm_term_eq]
        split_ifs with hn
        · simp [hn]
        · rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

private theorem normLeFinrank_9 (c : NumberFieldToFunIdealModulusData K) (n : ℕ) :
    ‖c.heightOneSpectrumIcc n‖ ≤ Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n :=
  (c.normBoundInProof_48 n).trans (InfinitePlaceIsDedekindDomainTheory.finrankBound_17 n)

theorem lSeriesSummable (c : NumberFieldToFunIdealModulusData K) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable c.heightOneSpectrumIcc s := by
  unfold LSeriesSummable
  exact Summable.of_norm
    (summableLSeries _ _ (normLeFinrank_9 c) s hs)

theorem expIdentity_44 (c : NumberFieldToFunIdealModulusData K) {s : ℂ} (hs : 1 < s.re) :
    c.lSeriesCoeff s = exp (LSeries (fun n ↦ c.heightOneSpectrumIcc n / (Real.log n : ℂ)) s) := by
  exact (InfinitePlaceIsDedekindDomainTheory.lSeriesEqExp c.coeffEqOne_6 (fun s hs ↦ c.lSeriesSummableCoeff hs)
    (fun s hs ↦ c.lSeriesSummable hs) c.divisorsEqCoeff hs).1

theorem valueNeZero_187 (c : NumberFieldToFunIdealModulusData K) {s : ℂ} (hs : 1 < s.re) : c.lSeriesCoeff s ≠ 0 := by
  rw [expIdentity_44 c hs]
  exact Complex.exp_ne_zero _

theorem derivEqLSeries (c : NumberFieldToFunIdealModulusData K) {s : ℂ} (hs : 1 < s.re) :
    -deriv c.lSeriesCoeff s / c.lSeriesCoeff s = LSeries c.heightOneSpectrumIcc s := by
  exact (InfinitePlaceIsDedekindDomainTheory.lSeriesEqExp c.coeffEqOne_6 (fun s hs ↦ c.lSeriesSummableCoeff hs)
    (fun s hs ↦ c.lSeriesSummable hs) c.divisorsEqCoeff hs).2

theorem differentiableAtInProof_10 (c : NumberFieldToFunIdealModulusData K) {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ c.lSeriesCoeff s := by
  have h : LSeries.abscissaOfAbsConv c.coeff < (s.re : EReal) :=
    lt_of_le_of_lt c.lSeriesLeOne (by exact_mod_cast hs)
  exact (LSeries_hasDerivAt h).differentiableAt

theorem lSeriesLeFinrank (c : NumberFieldToFunIdealModulusData K) {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries c.heightOneSpectrumIcc s‖ ≤
      Module.finrank ℚ K * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
  exact lSeriesLeArithmeticFunction _ _ (normLeFinrank_9 c) s hs

end NumberFieldToFunIdealModulusData

namespace InfinitePlaceIsDedekindDomainTheory

variable {K : Type*} [Field K] [NumberField K]

private theorem dedekindZetaEqAckMembership (K : Type*) [Field K] [NumberField K] :
    dedekindZeta K = (NumberFieldToFunIdealModulusData.ackMembership K).lSeriesCoeff :=
  funext fun s ↦ (NumberFieldToFunIdealModulusData.ackMembershipEqDedekindZeta s).symm

private theorem ackMembershipIdentity_7 (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    (heightOneSpectrumIcc_2 K n : ℂ) = (NumberFieldToFunIdealModulusData.ackMembership K).heightOneSpectrumIcc n :=
  (NumberFieldToFunIdealModulusData.ackMembershipIdentity_6 n).symm

private theorem ackMembershipIdentity_8 (K : Type*) [Field K] [NumberField K] :
    (fun n ↦ (heightOneSpectrumIcc_2 K n : ℂ)) = (NumberFieldToFunIdealModulusData.ackMembership K).heightOneSpectrumIcc :=
  funext (ackMembershipIdentity_7 K)

theorem lSeriesSummable_2 {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (heightOneSpectrumIcc_2 K n : ℂ)) s := by
  rw [ackMembershipIdentity_8 K]
  exact (NumberFieldToFunIdealModulusData.ackMembership K).lSeriesSummable hs

theorem dedekindZetaEqExp {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = exp (LSeries (fun n ↦ (heightOneSpectrumIcc_2 K n : ℂ) / (Real.log n : ℂ)) s) := by
  simp only [ackMembershipIdentity_7 K, dedekindZetaEqAckMembership K]
  exact (NumberFieldToFunIdealModulusData.ackMembership K).expIdentity_44 hs

theorem dedekindZetaNeZero {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  rw [dedekindZetaEqAckMembership K]
  exact (NumberFieldToFunIdealModulusData.ackMembership K).valueNeZero_187 hs

theorem derivEqLSeries_2 {s : ℂ} (hs : 1 < s.re) :
    -deriv (dedekindZeta K) s / dedekindZeta K s = LSeries (fun n ↦ (heightOneSpectrumIcc_2 K n : ℂ)) s := by
  rw [dedekindZetaEqAckMembership K, ackMembershipIdentity_8 K]
  exact (NumberFieldToFunIdealModulusData.ackMembership K).derivEqLSeries hs

theorem differentiableAtDedekindZeta {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (dedekindZeta K) s := by
  rw [dedekindZetaEqAckMembership K]
  exact (NumberFieldToFunIdealModulusData.ackMembership K).differentiableAtInProof_10 hs

theorem lSeriesLeFinrank_2 {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries (fun n ↦ (heightOneSpectrumIcc_2 K n : ℂ)) s‖ ≤
      Module.finrank ℚ K * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
  rw [ackMembershipIdentity_8 K]
  exact (NumberFieldToFunIdealModulusData.ackMembership K).lSeriesLeFinrank hs

end InfinitePlaceIsDedekindDomainTheory

end DeductionImpl
