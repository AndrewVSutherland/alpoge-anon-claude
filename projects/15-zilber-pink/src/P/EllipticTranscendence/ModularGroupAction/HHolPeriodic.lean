import Mathlib
import P.EllipticTranscendence.ModularGroupAction.DifferentiableOnBallCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.I.HHolSubIntMulEqTheory

open Metric Filter Function Complex

noncomputable def hHol (f : ℂ → ℂ) : ℂ → ℂ := fun u => if 0 < u.im then f u else 0

theorem periodicInProof_5 (f : ℂ → ℂ) (hper : ∀ u ∈ JInvariantUnlikelyIntersections.HsInProof, f (u + 1) = f u) :
    Periodic (hHol f) 1 := by
  intro u
  have himImpl : (u + 1).im = u.im := by simp
  unfold hHol
  rw [himImpl]
  split_ifs with h
  · exact hper u h
  · rfl

theorem hHolEq (f : ℂ → ℂ) {u : ℂ} (hu : u ∈ JInvariantUnlikelyIntersections.HsInProof) : hHol f u = f u := by
  have h : 0 < u.im := hu
  simp [hHol, h]

theorem differentiableAtInProof_31 (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f JInvariantUnlikelyIntersections.HsInProof) {u : ℂ} (hu : 0 < u.im) :
    DifferentiableAt ℂ (hHol f) u := by
  have hopen : IsOpen JInvariantUnlikelyIntersections.HsInProof := isOpen_lt continuous_const Complex.continuous_im
  have hmem : JInvariantUnlikelyIntersections.HsInProof ∈ nhds u := hopen.mem_nhds hu
  have hfu : DifferentiableAt ℂ f u := (hf u hu).differentiableAt hmem
  refine hfu.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with v hvImpl
  exact hHolEq f hvImpl

theorem normLeMax_15 (f : ℂ → ℂ) (K : ℝ) (hper : ∀ u ∈ JInvariantUnlikelyIntersections.HsInProof, f (u + 1) = f u)
    (hb : ∀ u ∈ JInvariantUnlikelyIntersections.HsInProof, |u.re| ≤ 1 → ‖f u‖ ≤ K) (u : ℂ) : ‖hHol f u‖ ≤ max K 0 := by
  by_cases h : 0 < u.im
  · have hp := periodicInProof_5 f hper
    have e1 : hHol f (u - (⌊u.re⌋ : ℤ) * 1) = hHol f u := hp.sub_int_mul_eq ⌊u.re⌋
    rw [← e1]
    have hvImpl : (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1).im = u.im := by simp
    have hMulEqFract : (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1).re = Int.fract u.re := by
      show _ = u.re - (⌊u.re⌋ : ℝ)
      simp
    have hmem : (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1) ∈ JInvariantUnlikelyIntersections.HsInProof := by
      show 0 < (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1).im
      rw [hvImpl]; exact h
    rw [hHolEq f hmem]
    refine le_trans (hb _ hmem ?_) (le_max_left _ _)
    rw [hMulEqFract, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · simp [hHol, h]

end JInvariantUnlikelyIntersections.I.HHolSubIntMulEqTheory

namespace JInvariantUnlikelyIntersections.I

open Metric Filter Function Complex JInvariantUnlikelyIntersections.I.HHolSubIntMulEqTheory

theorem periodicOnePos : JInvariantUnlikelyIntersections.I.MaxSynthPendingDepthPiPosTheory.DifferentiableOnBallCondition_9 := by
  intro f K hf hper hb
  have hp := periodicInProof_5 f hper
  have hh : (0 : ℝ) < 1 := one_pos
  have hComapAtTop : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
    preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))
  have h_hol : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ (hHol f) z := by
    filter_upwards [hComapAtTop] with z hz
    exact differentiableAtInProof_31 f hf hz
  have h_bd : Filter.BoundedAtFilter (comap Complex.im atTop) (hHol f) := by
    refine Asymptotics.IsBigO.of_bound (max K 0) (Eventually.of_forall fun z => ?_)
    simpa using normLeMax_15 f K hper hb z
  refine ⟨Periodic.cuspFunction 1 (hHol f), ?_, ?_⟩
  · intro q hq
    refine DifferentiableAt.differentiableWithinAt ?_
    have hq1Impl : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
    by_cases hq0Impl : q = 0
    · subst hq0Impl
      exact Periodic.differentiableAt_cuspFunction_zero hh hp h_hol h_bd
    · have himImpl : 0 < (Periodic.invQParam 1 q).im := by
        rw [Periodic.im_invQParam]
        have differentiableOnEqExp : Real.log ‖q‖ < 0 :=
          Real.log_neg (norm_pos_iff.mpr hq0Impl) hq1Impl
        have hpi := Real.pi_pos
        have : -(1 : ℝ) / (2 * Real.pi) < 0 := by
          apply div_neg_of_neg_of_pos <;> linarith
        nlinarith
      have e := Periodic.qParam_right_inv (h := 1) one_ne_zero hq0Impl
      rw [← e]
      exact Periodic.differentiableAt_cuspFunction one_ne_zero hp (differentiableAtInProof_31 f hf himImpl)
  · intro u hu
    rw [JInvariantUnlikelyIntersections.periodicIdentity_3, Periodic.eq_cuspFunction one_ne_zero hp, hHolEq f hu]

end JInvariantUnlikelyIntersections.I
