module
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.CircleAverageEqLog
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.LogLeCircleAverage2

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

private theorem analyticOnNhdOfComplex_2 {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (z : ℍ) : AnalyticOnNhd ℂ (fun w ↦ F (ofComplex (upperHalfPlane_3 z w))) (Metric.ball 0 1) := by
  have h₁ : DifferentiableOn ℂ (F ∘ ofComplex) {w : ℂ | 0 < w.im} := mdifferentiable_iff.mp hF
  have h₂ : DifferentiableOn ℂ ((F ∘ ofComplex) ∘ upperHalfPlane_3 z) (Metric.ball 0 1) :=
    h₁.comp (analyticOnNhdMetric z).differentiableOn
      fun w hw ↦ valuePos_76 z (mem_ball_zero_iff.mp hw)
  exact h₂.analyticOnNhd Metric.isOpen_ball

private theorem metricInclusion {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Metric.sphere (0 : ℂ) |r| ⊆ Metric.ball 0 1 := by
  intro w hw
  rw [mem_sphere_zero_iff_norm, abs_of_nonneg hr₀] at hw
  rw [mem_ball_zero_iff, hw]
  exact hr₁

private theorem logIdentity_159 (F : ℍ → ℂ) (k : ℝ) (z : ℍ) {w : ℂ}
    (hw : ‖w‖ < 1) (hF : F (ofComplex (upperHalfPlane_3 z w)) ≠ 0) :
    Real.log (supportHouse_2 k F (ofComplex (upperHalfPlane_3 z w))) =
      Real.log ‖F (ofComplex (upperHalfPlane_3 z w))‖ + k * Real.log (upperHalfPlane_3 z w).im := by
  have himImpl := valuePos_76 z hw
  have hcoe : (ofComplex (upperHalfPlane_3 z w)).im = (upperHalfPlane_3 z w).im := by
    rw [ofComplex_apply_of_im_pos himImpl]
    rfl
  rw [supportHouse_2, hcoe, Real.log_mul (norm_ne_zero_iff.mpr hF) (Real.rpow_pos_of_pos himImpl k).ne',
    Real.log_rpow himImpl]

private theorem circleIntegrableLog_3 (k : ℝ) (z : ℍ) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr₁ : r < 1) : CircleIntegrable (fun w ↦ k * Real.log (upperHalfPlane_3 z w).im) 0 r := by
  have hsub := metricInclusion hr₀ hr₁
  refine ContinuousOn.circleIntegrable' (continuousOn_const.mul (ContinuousOn.log ?_ ?_))
  · exact Complex.continuous_im.comp_continuousOn
      ((analyticOnNhdMetric z).continuousOn.mono hsub)
  · exact fun w hw ↦ (valuePos_76 z (mem_ball_zero_iff.mp (hsub hw))).ne'

private theorem logEqFilter_2 {F : ℍ → ℂ} (k : ℝ) (z : ℍ) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr₁ : r < 1)
    (hNeInProof : ∀ᶠ w in Filter.codiscreteWithin (Metric.ball (0 : ℂ) 1),
      F (ofComplex (upperHalfPlane_3 z w)) ≠ 0) :
    (fun w ↦ Real.log (supportHouse_2 k F (ofComplex (upperHalfPlane_3 z w)))) =ᶠ[
      Filter.codiscreteWithin (Metric.sphere (0 : ℂ) |r|)]
      fun w ↦ Real.log ‖F (ofComplex (upperHalfPlane_3 z w))‖ + k * Real.log (upperHalfPlane_3 z w).im := by
  have hsub := metricInclusion hr₀ hr₁
  filter_upwards [Filter.codiscreteWithin_mono hsub hNeInProof,
    Filter.self_mem_codiscreteWithin (Metric.sphere (0 : ℂ) |r|)] with w hw hws
  exact logIdentity_159 F k z (mem_ball_zero_iff.mp (hsub hws)) hw

theorem circleIntegrableLog_2 {F : ℍ → ℂ}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (k : ℝ) (z : ℍ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    CircleIntegrable (fun w ↦ Real.log (supportHouse_2 k F (ofComplex (upperHalfPlane_3 z w)))) 0 r := by
  rcases (analyticOnNhdOfComplex_2 hF z).eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_ball (0 : ℂ) 1).isPreconnected with h0 | hNeInProof
  · have hsub := metricInclusion hr₀ hr₁
    refine (circleIntegrable_congr fun w hw ↦ ?_).mpr (circleIntegrable_const 0 0 r)
    have h := h0 (hsub hw)
    simp only [Pi.zero_apply] at h
    simp [supportHouse_2, h]
  · exact ((circleIntegrableLog hF z hr₀ hr₁).add
      (circleIntegrableLog_3 k z hr₀ hr₁)).congr_codiscreteWithin
      (logEqFilter_2 k z hr₀ hr₁ hNeInProof).symm

theorem logLeCircleAverage_4 {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (k : ℝ) {z : ℍ} (hz : F z ≠ 0) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Real.log (supportHouse_2 k F z) ≤
      Real.circleAverage (fun w ↦ Real.log (supportHouse_2 k F (ofComplex (upperHalfPlane_3 z w)))) 0 r -
        k * Real.log (1 - r ^ 2) := by
  have hvalImpl : F (ofComplex (upperHalfPlane_3 z 0)) = F z := by rw [zIdentity_33, ofComplex_apply]
  rcases hr₀.eq_or_lt with rfl | hr
  · simp [zIdentity_33, ofComplex_apply]
  have hRangeInclusion : Real.log (supportHouse_2 k F z) = Real.log ‖F z‖ + k * Real.log z.im := by
    rw [supportHouse_2, Real.log_mul (norm_ne_zero_iff.mpr hz) (Real.rpow_pos_of_pos z.im_pos k).ne',
      Real.log_rpow z.im_pos]
  rcases (analyticOnNhdOfComplex_2 hF z).eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_ball (0 : ℂ) 1).isPreconnected with h0 | hNeInProof
  · have h := h0 (Metric.mem_ball_self one_pos)
    simp only [Pi.zero_apply, hvalImpl] at h
    exact absurd h hz
  have haddImpl : Real.circleAverage
      (fun w ↦ Real.log ‖F (ofComplex (upperHalfPlane_3 z w))‖ + k * Real.log (upperHalfPlane_3 z w).im) 0 r =
      Real.circleAverage (fun w ↦ Real.log ‖F (ofComplex (upperHalfPlane_3 z w))‖) 0 r +
        Real.circleAverage (fun w ↦ k * Real.log (upperHalfPlane_3 z w).im) 0 r :=
    Real.circleAverage_add (circleIntegrableLog hF z hr₀ hr₁)
      (circleIntegrableLog_3 k z hr₀ hr₁)
  have himImpl : Real.circleAverage (fun w ↦ k * Real.log (upperHalfPlane_3 z w).im) 0 r =
      k * (Real.log z.im + Real.log (1 - r ^ 2)) := by
    rw [← circleAverageEqLog z hr₀ hr₁]
    exact Real.circleAverage_fun_smul (𝕜 := ℝ) (E := ℝ) (a := k)
  have hJImpl := logLeCircleAverage_5 hF hz hr₀ hr₁
  rw [Real.circleAverage_congr_codiscreteWithin (logEqFilter_2 k z hr₀ hr₁ hNeInProof)
    hr.ne', haddImpl, himImpl, hRangeInclusion]
  linarith [mul_add k (Real.log z.im) (Real.log (1 - r ^ 2))]

end UpperHalfPlane
