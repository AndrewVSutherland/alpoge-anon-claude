import Mathlib
import P.ClassFieldTheory.RiemannHypothesisReductions.Dslope
import P.ClassFieldTheory.RiemannHypothesisReductions.DslopeIdentity

namespace DeductionImpl

namespace SchemeSettingImpl

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable (hFE : NumberFieldDifferentiableCondition_2) (K : Type) [Field K] [NumberField K]

private lemma gammaNeZero_2 {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos hs)
  have h : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [cpow_def_of_ne_zero h]
  exact exp_ne_zero _

private lemma discrNeZero_4 (K : Type) [Field K] [NumberField K] (w : ℂ) :
    ((|(discr K : ℝ)| : ℝ) : ℂ) ^ w ≠ 0 := by
  have hc : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero, abs_ne_zero]
    exact_mod_cast discr_ne_zero K
  rw [cpow_def_of_ne_zero hc]
  exact exp_ne_zero _

theorem dslopeEqDedekindZeta {s : ℂ} (hs : 1 < s.re) :
    dslopeInProof hFE K s = (s - 1) * dedekindZeta K s := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_re] at hs
    linarith
  have hpos : 0 < s.re := by linarith
  have g1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hpos
  have g2 : Gammaℂ s ≠ 0 := gammaNeZero_2 hpos
  have c1 := discrNeZero_4 K (s / 2)
  have hGammaNePowNeZero_2 : Gammaℝ s ^ nrRealPlaces K ≠ 0 := pow_ne_zero _ g1
  have hGammaNePowNeZero : Gammaℂ s ^ nrComplexPlaces K ≠ 0 := pow_ne_zero _ g2
  rw [dslopeIdentity hFE K hs0, mvPolynomialDiscr, InfinitePlaceIsDedekindDomainTheory.mvPolynomialEqDiscr hFE K hs, inv_pow, inv_pow,
    neg_div, cpow_neg]
  field_simp

theorem mvPolynomialIff_17 {s : ℂ} (hs : 0 < s.re) :
    mvPolynomialDiscr hFE K s = 0 ↔ InfinitePlaceIsDedekindDomainTheory.mvPolynomialInProof_38 hFE K s = 0 := by
  have g1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have g2 : Gammaℂ s ≠ 0 := gammaNeZero_2 hs
  have c1 := discrNeZero_4 K (-s / 2)
  rw [mvPolynomialDiscr]
  simp only [mul_eq_zero, pow_eq_zero_iff', inv_eq_zero, g1, g2, c1, false_and, or_false]

end SchemeSettingImpl

end DeductionImpl
