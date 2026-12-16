module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.ArtinLSeriesCondition
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

namespace ArtinLSeries.FiniteDimensionalSubalgebraCondition.NrRealPlacesDedekindZetaTheory

open NumberField NumberField.InfinitePlace Complex

open scoped Real

namespace DifferentiableAtGammaGammaNeZeroOfTheory

theorem gammaNeZero_3 {s : ℂ} (hs : 0 < s.re) : Gammaℝ s ≠ 0 := by
  show (π : ℂ) ^ (-s / 2) * Gamma (s / 2) ≠ 0
  refine mul_ne_zero ?_ (Gamma_ne_zero_of_re_pos (by simpa using half_pos hs))
  rw [Ne, cpow_eq_zero_iff]
  exact fun h => ofReal_ne_zero.2 Real.pi_ne_zero h.1

theorem gammaNeZero {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  show 2 * (2 * (π : ℂ)) ^ (-s) * Gamma s ≠ 0
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos hs)
  rw [Ne, cpow_eq_zero_iff]
  exact fun h => mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) h.1

theorem differentiableAtGamma_3 {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gamma s := by
  refine differentiableAt_Gamma s fun m h => ?_
  rw [h] at hs
  have := Nat.cast_nonneg (α := ℝ) m
  simp at hs
  linarith

theorem differentiableAtGamma_6 {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  have h2 : DifferentiableAt ℂ (fun t : ℂ => Gamma (t / 2)) s :=
    (differentiableAtGamma_3 (s := s / 2) (by simpa using half_pos hs)).comp s
      (differentiableAt_id.div_const 2)
  have h1 : DifferentiableAt ℂ (fun t : ℂ => (π : ℂ) ^ (-t / 2)) s :=
    (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl (ofReal_ne_zero.2 Real.pi_ne_zero))
  exact h1.mul h2

theorem differentiableAtGamma_2 {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℂ s := by
  have h1 : DifferentiableAt ℂ (fun t : ℂ => (2 * (π : ℂ)) ^ (-t)) s :=
    differentiableAt_id.neg.const_cpow
      (Or.inl (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)))
  exact ((differentiableAt_const (2 : ℂ)).mul h1).mul (differentiableAtGamma_3 hs)

end DifferentiableAtGammaGammaNeZeroOfTheory

open DifferentiableAtGammaGammaNeZeroOfTheory in
theorem valueNeZero_294 (K : Type) [Field K] [NumberField K]
    (nhdsInProof : ZeroFreeHalfPlane.HasZeroFreeRegularizedZetaContinuation K (1 / 2)) (ξ : ℂ → ℂ) (hξ : Differentiable ℂ ξ)
    (hsym : ∀ s : ℂ, ξ (1 - s) = ξ s)
    (he : ∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s) :
    ∀ s : ℂ, s.re ≠ 1 / 2 → ξ s ≠ 0 := by
  obtain ⟨Z, hZIdentity, hZe, hZ0⟩ := nhdsInProof
  set c : ℂ := ((|(discr K : ℝ)| : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 :=
    ofReal_ne_zero.2 (abs_ne_zero.2 (by exact_mod_cast NumberField.discr_ne_zero K))
  set U : Set ℂ := {s : ℂ | 1 / 2 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hreImpl : ∀ s ∈ U, 0 < s.re := fun s hs => lt_trans (by norm_num) hs
  set F : ℂ → ℂ := fun s => s * c ^ (s / 2) * Gammaℝ s ^ nrRealPlaces K *
    Gammaℂ s ^ nrComplexPlaces K * Z s with hF
  have finiteDimensionalInProof_43 : DifferentiableOn ℂ F U := fun s hs => by
    have h0 := hreImpl s hs
    have hcp : DifferentiableAt ℂ (fun t : ℂ => c ^ (t / 2)) s :=
      (differentiableAt_id.div_const 2).const_cpow (Or.inl hc0)
    exact ((((differentiableAt_id.mul hcp).mul ((differentiableAtGamma_6 h0).pow _)).mul
      ((differentiableAtGamma_2 h0).pow _)).mul ((hZIdentity s hs).differentiableAt (hUo.mem_nhds hs))).differentiableWithinAt
  have hEqImpl : Set.EqOn ξ F U := by
    refine (hξ.differentiableOn.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
      (finiteDimensionalInProof_43.analyticOnNhd hUo) (convex_halfSpace_re_gt (1 / 2)).isPreconnected
      (show (1 : ℝ) / 2 < (2 : ℂ).re by norm_num) ?_
    have hV : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)
    filter_upwards [hV] with s hs
    rw [he s hs, hF]
    simp only
    rw [hZe s hs]
    ring
  have hpos : ∀ s ∈ U, ξ s ≠ 0 := fun s hs => by
    rw [hEqImpl hs]
    have h0 := hreImpl s hs
    have hs0 : s ≠ 0 := fun h => by
      rw [h] at h0
      simp at h0
    have hcs : c ^ (s / 2) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      exact fun h => hc0 h.1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 hcs)
      (pow_ne_zero _ (gammaNeZero_3 h0))) (pow_ne_zero _ (gammaNeZero h0))) (hZ0 s hs)
  intro s hs
  rcases lt_or_gt_of_ne hs with h | h
  · rw [← hsym s]
    apply hpos
    show 1 / 2 < (1 - s).re
    simp only [sub_re, one_re]
    linarith
  · exact hpos s h

end ArtinLSeries.FiniteDimensionalSubalgebraCondition.NrRealPlacesDedekindZetaTheory
