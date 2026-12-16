import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.IdealLSeries.MvPolynomial
import P.ClassFieldTheory.IdealLSeries.LSeriesLeFinrank

namespace DeductionImpl

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace InfinitePlaceIsDedekindDomainTheory

variable (hFE : NumberFieldDifferentiableCondition_2) (K : Type) [Field K] [NumberField K]

private lemma discrNeZero_2 (K : Type) [Field K] [NumberField K] :
    (((|(discr K : ℝ)| : ℝ) : ℂ)) ≠ 0 :=
  ofReal_ne_zero.mpr (abs_ne_zero.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))

private lemma gammaNeZero {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos hs)
  intro h
  have h2 := ((cpow_eq_zero_iff _ _).mp h).1
  have : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact this h2

private lemma differentiableAtGamma_5 {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  have h := (differentiable_Gammaℝ_inv s).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
  have e : (fun z ↦ (Gammaℝ z)⁻¹)⁻¹ = Gammaℝ := by funext z; simp
  rwa [e] at h

private lemma differentiableAtGamma_4 {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℂ s := by
  have h := (differentiable_Gammaℂ_inv s).inv (inv_ne_zero (gammaNeZero hs))
  have e : (fun z ↦ (Gammaℂ z)⁻¹)⁻¹ = Gammaℂ := by funext z; simp
  rwa [e] at h

theorem mvPolynomialNeZero_42 {s : ℂ} (hs : 1 < s.re) : mvPolynomialInProof_38 hFE K s ≠ 0 := by
  have hs0 : 0 < s.re := by linarith
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hs)
  have hA : (((|(discr K : ℝ)| : ℝ) : ℂ)) ^ (s / 2) ≠ 0 := fun h ↦
    discrNeZero_2 K ((cpow_eq_zero_iff _ _).mp h).1
  rw [mvPolynomialEqDiscr hFE K hs]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) hA)
    (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs0))) (pow_ne_zero _ (gammaNeZero hs0)))
    (dedekindZetaNeZero (K := K) hs)

theorem derivEqLog {s : ℂ} (hs : 1 < s.re) :
    deriv (mvPolynomialInProof_38 hFE K) s / mvPolynomialInProof_38 hFE K s = 1 / s + 1 / (s - 1) +
      ((Real.log |(discr K : ℝ)| / 2 : ℝ) : ℂ) + nrRealPlaces K * (deriv Gammaℝ s / Gammaℝ s) +
      nrComplexPlaces K * (deriv Gammaℂ s / Gammaℂ s) -
      LSeries (fun n ↦ (heightOneSpectrumIcc_2 K n : ℂ)) s := by
  have hs0 : 0 < s.re := by linarith
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hs)
  set a : ℂ := (((|(discr K : ℝ)| : ℝ) : ℂ)) with mvPowerSeriesSlice
  have ha : a ≠ 0 := discrNeZero_2 K
  have hA : a ^ (s / 2) ≠ 0 := fun h ↦ ha ((cpow_eq_zero_iff _ _).mp h).1
  have emptyInProof_10 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs0
  have conjInProof : Gammaℂ s ≠ 0 := gammaNeZero hs0
  have hB : Gammaℝ s ^ nrRealPlaces K ≠ 0 := pow_ne_zero _ emptyInProof_10
  have hC : Gammaℂ s ^ nrComplexPlaces K ≠ 0 := pow_ne_zero _ conjInProof
  have hZImpl : dedekindZeta K s ≠ 0 := dedekindZetaNeZero (K := K) hs
  have d0 : DifferentiableAt ℂ (fun z : ℂ ↦ z) s := differentiableAt_id
  have d1 : DifferentiableAt ℂ (fun z : ℂ ↦ z - 1) s := differentiableAt_id.sub_const 1
  have dA : DifferentiableAt ℂ (fun z : ℂ ↦ a ^ (z / 2)) s :=
    (differentiableAt_id.div_const 2).const_cpow (Or.inl ha)
  have hGamma_2 := differentiableAtGamma_5 hs0
  have hGamma_3 := differentiableAtGamma_4 hs0
  have dBImpl : DifferentiableAt ℂ (fun z ↦ Gammaℝ z ^ nrRealPlaces K) s := hGamma_2.pow _
  have modularFormDiscriminant_2 : DifferentiableAt ℂ (fun z ↦ Gammaℂ z ^ nrComplexPlaces K) s := hGamma_3.pow _
  have derivationInProof_3 : DifferentiableAt ℂ (dedekindZeta K) s := differentiableAtDedekindZeta (K := K) hs
  have hopen : {z : ℂ | 1 < z.re} ∈ nhds s :=
    IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re) hs
  have heq : mvPolynomialInProof_38 hFE K =ᶠ[nhds s] (fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1) *
      (fun z : ℂ ↦ a ^ (z / 2)) * (fun z ↦ Gammaℝ z ^ nrRealPlaces K) *
      (fun z ↦ Gammaℂ z ^ nrComplexPlaces K) * dedekindZeta K := by
    filter_upwards [hopen] with z hz
    rw [mvPolynomialEqDiscr hFE K hz]
    rfl
  rw [← logDeriv_apply, (logDeriv_congr_nhds heq).eq_of_nhds]
  have n2Impl : ((fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1)) s ≠ 0 := mul_ne_zero h0 h1
  have toNNRealSubmodule : ((fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1) * (fun z : ℂ ↦ a ^ (z / 2))) s ≠ 0 :=
    mul_ne_zero n2Impl hA
  have powBoundInProof_3 : ((fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1) * (fun z : ℂ ↦ a ^ (z / 2)) *
      (fun z ↦ Gammaℝ z ^ nrRealPlaces K)) s ≠ 0 := mul_ne_zero toNNRealSubmodule hB
  have addLePow : ((fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1) * (fun z : ℂ ↦ a ^ (z / 2)) *
      (fun z ↦ Gammaℝ z ^ nrRealPlaces K) * (fun z ↦ Gammaℂ z ^ nrComplexPlaces K)) s ≠ 0 :=
    mul_ne_zero powBoundInProof_3 hC
  have q2Impl := d0.mul d1
  have q3Impl := q2Impl.mul dA
  have q4Impl := q3Impl.mul dBImpl
  have q5 := q4Impl.mul modularFormDiscriminant_2
  rw [logDeriv_mul s addLePow hZImpl q5 derivationInProof_3, logDeriv_mul s powBoundInProof_3 hC q4Impl modularFormDiscriminant_2, logDeriv_mul s toNNRealSubmodule hB q3Impl dBImpl,
    logDeriv_mul s n2Impl hA q2Impl dA]
  rw [logDeriv_mul s h0 h1 d0 d1]
  rw [logDeriv_fun_pow hGamma_2, logDeriv_fun_pow hGamma_3]
  have e0 : logDeriv (fun z : ℂ ↦ z) s = 1 / s := logDeriv_id' s
  have e1 : logDeriv (fun z : ℂ ↦ z - 1) s = 1 / (s - 1) := by
    rw [logDeriv_apply]
    simp
  have eA : logDeriv (fun z : ℂ ↦ a ^ (z / 2)) s =
      ((Real.log |(discr K : ℝ)| / 2 : ℝ) : ℂ) := by
    have hd : HasDerivAt (fun z : ℂ ↦ a ^ (z / 2)) (a ^ (s / 2) * Complex.log a * (1 / 2)) s :=
      ((hasDerivAt_id s).div_const 2).const_cpow (Or.inl ha)
    rw [logDeriv_apply, hd.deriv, ofReal_div, ofReal_log (abs_nonneg _), ← mvPowerSeriesSlice]
    push_cast
    field_simp
  have eZ : logDeriv (dedekindZeta K) s = -LSeries (fun n ↦ (heightOneSpectrumIcc_2 K n : ℂ)) s := by
    rw [logDeriv_apply, ← derivEqLSeries_2 (K := K) hs]
    ring
  rw [e0, e1, eA, eZ, logDeriv_apply, logDeriv_apply]
  ring

end InfinitePlaceIsDedekindDomainTheory

end DeductionImpl
