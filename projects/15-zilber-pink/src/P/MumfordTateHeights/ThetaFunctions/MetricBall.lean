import Mathlib
import P.MumfordTateHeights.ThetaFunctions.DualAddSubgroup
set_option autoImplicit false

namespace ThetaFunctions

open Complex Filter Topology

theorem metricBall_2 : CardBallCondition := by
  intro ι _ _ E J f g hf hg hfg
  by_contra hNeInProof
  obtain ⟨rEqZero, hg0⟩ := not_or.mp hNeInProof
  obtain ⟨q, hq⟩ : ∃ q, f q ≠ 0 := by simpa using Function.ne_iff.mp rEqZero
  obtain ⟨q', hq'⟩ : ∃ q', g q' ≠ 0 := by simpa using Function.ne_iff.mp hg0
  set w := q' - q with hw
  set e : ℂ → ℂ := fun t => exp ((Real.pi * ‖t‖ ^ 2 * detIdentity E J w / 2 : ℝ) : ℂ) with he
  set F : ℂ → ℂ := fun t => subringInProof_7 E q f (integralBound J t w) * e t with hF
  set G : ℂ → ℂ := fun t => subringInProof_7 E q g (integralBound J t w) * e t with hG
  have finiteDimensionalInProof_43 : Differentiable ℂ F := hf.existsNeZeroInjective q w
  have differentiableAtInProof_33 : Differentiable ℂ G := hg.existsNeZeroInjective q w
  have hFG : ∀ t, F t * G t = 0 := by
    intro t
    have h := hfg (integralBound J t w + q)
    calc F t * G t
        = (f (integralBound J t w + q) * g (integralBound J t w + q)) * (eeImpl (subringIdentity E q (integralBound J t w) / 2) * e t) ^ 2 := by
          simp only [hF, hG, subringInProof_7]
          ring
      _ = 0 := by rw [h, zero_mul]
  have hF0 : F 0 ≠ 0 := by
    have hcs : integralBound J 0 w = 0 := by simp [integralBound]
    simp only [hF, he, subringInProof_7, hcs, zero_add]
    exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) hq) (exp_ne_zero _)
  have hG1Impl : G 1 ≠ 0 := by
    have hcs : integralBound J 1 w = w := by simp [integralBound]
    have hq'' : w + q = q' := by simp [hw]
    simp only [hG, he, subringInProof_7, hcs, hq'']
    exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) hq') (exp_ne_zero _)
  have hTaylorIdentity : G =ᶠ[𝓝 0] 0 := by
    filter_upwards [finiteDimensionalInProof_43.continuous.continuousAt.eventually_ne hF0] with t ht
    exact (mul_eq_zero.mp (hFG t)).resolve_left ht
  have hAnalyticAtEqAnalyticOnNhd : AnalyticOnNhd ℂ G Set.univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr differentiableAtInProof_33
  exact hG1Impl (hAnalyticAtEqAnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) hTaylorIdentity (Set.mem_univ 1))

end ThetaFunctions
