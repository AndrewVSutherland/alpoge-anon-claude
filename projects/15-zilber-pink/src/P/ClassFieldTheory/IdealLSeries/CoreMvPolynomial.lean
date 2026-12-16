import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.CardValuationSubringCondition
import P.ClassFieldTheory.IdealLSeries.MvPolynomial
import P.ClassFieldTheory.IdealLSeries.AckMembershipIdentity
import P.ClassFieldTheory.IdealLSeries.DiscrCastNeZeroEq
import P.ClassFieldTheory.IdealLSeries.MvPolynomialLeExp
import P.ClassFieldTheory.IdealLSeries.DerivEqLog
import P.ClassFieldTheory.IdealLSeries.MvPolynomialEqStarRingEnd

namespace DeductionImpl

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace InfinitePlaceIsDedekindDomainTheory

private lemma differentiableAtGamma {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Gammaℝ s := by
  have h := (differentiable_Gammaℝ_inv s).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
  have he : (fun t : ℂ ↦ (Gammaℝ t)⁻¹)⁻¹ = Gammaℝ := by
    funext t
    simp
  rwa [he] at h

private lemma derivEqLogDeriv {s : ℂ} (hs : 0 < s.re) :
    deriv Gammaℂ s / Gammaℂ s = logDeriv Gammaℝ s + logDeriv Gammaℝ (s + 1) := by
  have hs1 : 0 < (s + 1).re := by simp; linarith
  have hfunImpl : Gammaℂ = Gammaℝ * (Gammaℝ ∘ fun t : ℂ ↦ t + 1) := by
    funext t
    simp [Gammaℝ_mul_Gammaℝ_add_one]
  have hg : DifferentiableAt ℂ (fun t : ℂ ↦ t + 1) s := by fun_prop
  rw [← logDeriv_apply, hfunImpl, logDeriv_mul s (Gammaℝ_ne_zero_of_re_pos hs)
    (by simpa using Gammaℝ_ne_zero_of_re_pos hs1) (differentiableAtGamma hs)
    ((differentiableAtGamma hs1).comp s hg)]
  have hc := logDeriv_comp (f := Gammaℝ) (g := fun t : ℂ ↦ t + 1)
    (differentiableAtGamma hs1) hg
  rw [hc]
  simp

theorem coreMvPolynomial (hL : NumberFieldDifferentiableCondition_3) (hFE : NumberFieldDifferentiableCondition_2) (hO : NumberFieldDifferentiableCondition_4) (K : Type) [Field K]
    [NumberField K] :
    Core.DifferentiableExpCondition_3 (mvPolynomialInProof_38 hFE K) (fun n ↦ (heightOneSpectrumIcc_2 K n : ℂ)) 1
      (nrRealPlaces K + nrComplexPlaces K) (nrComplexPlaces K) |(discr K : ℝ)| := by
  refine ⟨differentiableMvPolynomial hFE K, mvPolynomialLeExp hFE hO K, fun s h ↦ discrCastNeZeroEq hL hFE K h,
    ?_, ?_, ?_⟩
  · have hd : discr K ≠ 0 := discr_ne_zero K
    have h1 : (1 : ℤ) ≤ |discr K| := Int.one_le_abs hd
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|discr K| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using h2
  · intro n
    have hrank := card_add_two_mul_card_eq_rank K
    rw [Complex.norm_real, Real.norm_of_nonneg (valueNonneg_96 n)]
    refine (finrankBound_17 n).trans (le_of_eq ?_)
    rw [← hrank]
    push_cast
    ring
  · intro s hs
    have hs0 : 0 < s.re := by linarith
    rw [logDeriv_apply, derivEqLog hFE K hs, derivEqLogDeriv hs0, ← logDeriv_apply]
    unfold Core.logLogDeriv
    push_cast
    ring

theorem coreMvPolynomial_2 (hFE : NumberFieldDifferentiableCondition_2) (K : Type) [Field K] [NumberField K] :
    Core.CardValuationSubringCondition (mvPolynomialInProof_38 hFE K) := by
  intro s
  rw [mvPolynomialIdentity_98 hFE K, mvPolynomialEqStarRingEnd hFE K, Complex.norm_conj]

end InfinitePlaceIsDedekindDomainTheory

end DeductionImpl
