import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.DifferentiableOnEqBall

namespace DeductionImpl
namespace Core
namespace TendstoIioCondition

open Complex Filter Topology Metric

theorem derivLePow_2 (g : ℂ → ℂ) (c : ℂ) (R B : ℝ) (hR : 0 < R) (hB : 0 < B)
    (hg : DifferentiableOn ℂ g (ball c (4 * R))) (hNeInProof : ∀ z ∈ ball c (4 * R), g z ≠ 0)
    (hbdImpl : ∀ z ∈ ball c (4 * R), Real.log ‖g z‖ - Real.log ‖g c‖ ≤ B) :
    ‖deriv (logDeriv g) c‖ ≤ 4 * B / R ^ 2 := by
  obtain ⟨h, hh, h0, hexpImpl, hderImpl⟩ := differentiableOnEqBall_2 g c (4 * R) (by positivity) hg hNeInProof
  have hc : c ∈ ball c (4 * R) := mem_ball_self (by positivity)
  have hreImpl : ∀ z ∈ ball c (4 * R), (h z).re ≤ B := by
    intro z hz
    have hn := congrArg (fun w : ℂ => ‖w‖) (hexpImpl z hz)
    simp only [Complex.norm_exp, norm_div] at hn
    have differentiableOnEqExp : (h z).re = Real.log (‖g z‖ / ‖g c‖) := by rw [← hn, Real.log_exp]
    rw [differentiableOnEqExp, Real.log_div (norm_ne_zero_iff.mpr (hNeInProof z hz)) (norm_ne_zero_iff.mpr (hNeInProof c hc))]
    exact hbdImpl z hz
  have hmaps : ∀ w ∈ ball (0 : ℂ) (4 * R), c + w ∈ ball c (4 * R) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact hw
  have hf : DifferentiableOn ℂ (fun w => h (c + w)) (ball (0 : ℂ) (4 * R)) := by
    refine hh.comp ?_ hmaps
    exact ((differentiable_const c).add differentiable_id).differentiableOn
  have hf₁ : Set.MapsTo (fun w => h (c + w)) (ball (0 : ℂ) (4 * R)) {z | z.re ≤ B} := by
    intro w hw
    exact hreImpl _ (hmaps w hw)
  have hSphereMembership_2 : ∀ z ∈ sphere c R, ‖h z‖ ≤ 2 * B := by
    intro z hz
    have hznImpl : ‖z - c‖ = R := mem_sphere_iff_norm.mp hz
    have hw : z - c ∈ ball (0 : ℂ) (4 * R) := by
      rw [mem_ball_zero_iff, hznImpl]; linarith
    have hbc := Complex.borelCaratheodory_zero (f := fun w => h (c + w)) hB hf hf₁
      (by positivity) hw (by simpa using h0)
    simp only [add_sub_cancel, hznImpl] at hbc
    have h3 : 2 * B * R / (4 * R - R) = 2 * B / 3 := by
      field_simp; ring
    rw [h3] at hbc
    linarith
  have hclImpl : DiffContOnCl ℂ h (ball c R) :=
    hh.diffContOnCl_ball (closedBall_subset_ball (by linarith))
  have auxInProof := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hR hclImpl hSphereMembership_2
  have hitImpl : iteratedDeriv 2 h c = deriv (deriv h) c := by
    rw [iteratedDeriv_eq_iterate]; rfl
  have logHeightLeFinrank : deriv h =ᶠ[𝓝 c] logDeriv g :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hc) hderImpl
  rw [hitImpl, logHeightLeFinrank.deriv_eq] at auxInProof
  have hfac : ((Nat.factorial 2 : ℕ) : ℝ) * (2 * B) / R ^ 2 = 4 * B / R ^ 2 := by
    norm_num [Nat.factorial]; ring
  rw [hfac] at auxInProof
  exact auxInProof

end TendstoIioCondition
end Core
end DeductionImpl
