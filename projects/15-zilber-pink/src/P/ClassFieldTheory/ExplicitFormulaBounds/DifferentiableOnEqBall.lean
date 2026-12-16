import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare

namespace DeductionImpl
namespace Core
namespace TendstoIioCondition

open Complex Filter Topology Metric

theorem differentiableOnEqBall_2 (g : ℂ → ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball c r)) (hNeInProof : ∀ z ∈ ball c r, g z ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c r) ∧ h c = 0 ∧
      (∀ z ∈ ball c r, Complex.exp (h z) = g z / g c) ∧
      ∀ z ∈ ball c r, deriv h z = logDeriv g z := by
  have hU : IsOpen (ball c r) := isOpen_ball
  have hc : c ∈ ball c r := mem_ball_self hr
  have hgcImpl : g c ≠ 0 := hNeInProof c hc
  have han : AnalyticOnNhd ℂ g (ball c r) := hg.analyticOnNhd hU
  have torsionPoints : DifferentiableOn ℂ (deriv g) (ball c r) := han.deriv.differentiableOn
  have hLdNonneg : DifferentiableOn ℂ (logDeriv g) (ball c r) := by
    have h0 : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball c r) := torsionPoints.div hg hNeInProof
    convert h0 using 1
    funext z
    exact logDeriv_apply g z
  obtain ⟨H, hH0, hH⟩ := hLdNonneg.isExactOn_ball.with_val_at c 0
  refine ⟨H, ?_, hH0, ?_, ?_⟩
  · intro z hz
    exact (hH z hz).differentiableAt.differentiableWithinAt
  · intro z hz
    have hgd : ∀ w ∈ ball c r, HasDerivAt g (deriv g w) w := fun w hw =>
      (hg.differentiableAt (hU.mem_nhds hw)).hasDerivAt
    have hu : ∀ w ∈ ball c r,
        HasDerivAt (fun v => g v * Complex.exp (-(H v))) 0 w := by
      intro w hw
      have h1 := (hgd w hw).mul ((hH w hw).neg.cexp)
      convert h1 using 1
      have hw0 : g w ≠ 0 := hNeInProof w hw
      rw [logDeriv_apply]
      field_simp
      ring
    have hconst : g z * Complex.exp (-(H z)) = g c * Complex.exp (-(H c)) :=
      hU.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
        (fun w hw => (hu w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => (hu w hw).deriv) hz hc
    rw [hH0, neg_zero, Complex.exp_zero, mul_one, Complex.exp_neg] at hconst
    have hE : Complex.exp (H z) ≠ 0 := Complex.exp_ne_zero (H z)
    rw [eq_div_iff hgcImpl, ← hconst]
    field_simp
  · intro z hz
    exact (hH z hz).deriv

end TendstoIioCondition
end Core
end DeductionImpl
