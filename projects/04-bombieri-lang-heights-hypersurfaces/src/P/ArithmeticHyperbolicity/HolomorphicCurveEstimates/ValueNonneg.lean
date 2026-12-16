import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.IsLocalMinIsLocalMaxOfDerivDerivTheory

private lemma fderivNonneg_6 {v : ℂ → ℝ} {z : ℂ} (hvImpl : ContDiffAt ℝ 2 v z) (hminImpl : IsLocalMin v z)
    (w : ℂ) : 0 ≤ fderiv ℝ (fderiv ℝ v) z w w := by
  set φ : ℝ → ℝ := fun t => v (z + t • w)
  have logHeightLeFinrank : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 v y := hvImpl.eventually (by simp)
  have hlc : Continuous (fun t : ℝ => z + t • w) := by fun_prop
  have hLogBound_36 : Tendsto (fun t : ℝ => z + t • w) (𝓝 0) (𝓝 z) := by
    simpa using hlc.tendsto 0
  have hlinImpl : ∀ t : ℝ, HasDerivAt (fun s : ℝ => z + s • w) w t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const w).const_add z
  have hDifferentiableAtEqDifferentiable_2 : deriv φ =ᶠ[𝓝 0] fun t => fderiv ℝ v (z + t • w) w := by
    filter_upwards [hLogBound_36.eventually logHeightLeFinrank] with t ht
    have hd : DifferentiableAt ℝ v (z + t • w) := ht.differentiableAt (by norm_num)
    exact (hd.hasFDerivAt.comp_hasDerivAt t (hlinImpl t)).deriv
  have hfd : DifferentiableAt ℝ (fderiv ℝ v) z :=
    (hvImpl.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd2Impl : HasDerivAt (fun t : ℝ => fderiv ℝ v (z + t • w) w) (fderiv ℝ (fderiv ℝ v) z w w) 0 := by
    have h1 : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) z) (z + (0 : ℝ) • w) := by
      simpa using hfd.hasFDerivAt
    have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ v (z + t • w)) (fderiv ℝ (fderiv ℝ v) z w) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) h1 (hlinImpl 0)
    have h4 := h3.clm_apply (hasDerivAt_const (0 : ℝ) w)
    simpa using h4
  have hφ2 : deriv (deriv φ) 0 = fderiv ℝ (fderiv ℝ v) z w w := by
    rw [hDifferentiableAtEqDifferentiable_2.deriv_eq]; exact hd2Impl.deriv
  by_contra hneg
  push Not at hneg
  have hφ1 : deriv φ 0 = 0 := by
    rw [hDifferentiableAtEqDifferentiable_2.eq_of_nhds]; simp [hminImpl.fderiv_eq_zero]
  have hcont : ContinuousAt φ 0 := by
    have : ContinuousAt v (z + (0 : ℝ) • w) := by simpa using hvImpl.continuousAt
    exact ContinuousAt.comp (g := v) (f := fun t : ℝ => z + t • w) (x := (0 : ℝ)) this hlc.continuousAt
  have hmax : IsLocalMax φ 0 := isLocalMax_of_deriv_deriv_neg (by rw [hφ2]; exact hneg) hφ1 hcont
  have hIsLocalMinEqBy : IsLocalMin φ 0 := by
    have hm : IsLocalMin v (z + (0 : ℝ) • w) := by simpa using hminImpl
    exact IsLocalMin.comp_continuous (g := fun t : ℝ => z + t • w) (b := (0 : ℝ)) hm hlc.continuousAt
  have hconst : ∀ᶠ t in 𝓝 (0 : ℝ), φ t = φ 0 := by
    filter_upwards [hmax, hIsLocalMinEqBy] with t h1 h2 using le_antisymm h1 h2
  have hd0Impl : deriv φ =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    filter_upwards [hconst.eventually_nhds] with t ht
    have : φ =ᶠ[𝓝 t] fun _ => φ 0 := ht
    rw [this.deriv_eq]; simp
  have : deriv (deriv φ) 0 = 0 := by rw [hd0Impl.deriv_eq]; simp
  linarith

theorem valueNonneg_278 {v : ℂ → ℝ} {r : ℝ} (hvImpl : ∀ z ∈ ball (0 : ℂ) r, ContDiffAt ℝ 2 v z)
    (hc : ContinuousOn v (closedBall 0 r)) (hneg : ∀ z ∈ ball (0 : ℂ) r, fderivInProof v z 1 < 0)
    (hb : ∀ z ∈ sphere (0 : ℂ) r, 0 ≤ v z) : ∀ z ∈ closedBall (0 : ℂ) r, 0 ≤ v z := by
  intro z hz
  by_contra hlt
  push Not at hlt
  obtain ⟨z₀, hz₀, hminImpl⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMinOn ⟨z, hz⟩ hc
  have hv0Impl : v z₀ < 0 := lt_of_le_of_lt (hminImpl hz) hlt
  have hBallEqBy_7 : z₀ ∈ ball (0 : ℂ) r := by
    rcases (mem_closedBall.1 hz₀).lt_or_eq with h | h
    · exact mem_ball.2 h
    · exact absurd (hb z₀ (mem_sphere.2 h)) (not_le.2 hv0Impl)
  have hloc : IsLocalMin v z₀ :=
    hminImpl.isLocalMin (mem_of_superset (isOpen_ball.mem_nhds hBallEqBy_7) ball_subset_closedBall)
  have h1 := fderivNonneg_6 (hvImpl z₀ hBallEqBy_7) hloc 1
  have h2 := fderivNonneg_6 (hvImpl z₀ hBallEqBy_7) hloc (I • 1)
  have h3 := hneg z₀ hBallEqBy_7
  unfold fderivInProof at h3
  linarith

end Arithmetic.Hyperbolic.IsLocalMinIsLocalMaxOfDerivDerivTheory
