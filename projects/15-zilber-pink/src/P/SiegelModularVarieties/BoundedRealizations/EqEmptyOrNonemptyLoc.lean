import P.SiegelModularVarieties.BoundedRealizations.Hscalar
set_option autoImplicit false

namespace PureShimura.MonodromyFramework
open SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps

open Filter Topology

theorem eqEmptyOrNonemptyLoc : HscalarEmptyCondition := by
  intro hC g d e _ _ h S Γ hS hpre F F' hF
  rcases S.eq_empty_or_nonempty with hE | ⟨p0, hp0⟩
  · left
    intro p hp
    simp [hE] at hp
  obtain ⟨r, hr, 𝓑, -, memUnivPi, hcov⟩ := hS.loc p0.1 (hS.mem p0 hp0).1
  have hw0 : p0.1 ∈ Metric.ball p0.1 r := Metric.mem_ball_self hr
  obtain ⟨-, -, σ, hBall_16, -⟩ := hcov p0 hp0 hw0
  obtain ⟨hBall_17, hmem⟩ := memUnivPi σ hBall_16
  have isOpenInProof_33 : IsOpen (Metric.ball p0.1 r) := Metric.isOpen_ball
  have hcomp : ∀ G : inrIdentitySubmodule g d e → ℂ, (∀ p ∈ S, AnalyticAt ℂ G p) →
      AnalyticOnNhd ℂ (fun w => G (w, σ w)) (Metric.ball p0.1 r) := fun G hG w hw =>
    AnalyticAt.comp (f := fun x => (x, σ x)) (hG _ (hmem w hw)) (analyticAt_id.prod (hBall_17 w hw))
  have cardBound : ∀ G : inrIdentitySubmodule g d e → ℂ, (∀ p ∈ S, AnalyticAt ℂ G p) →
      (∀ w ∈ Metric.ball p0.1 r, G (w, σ w) = 0) → ∀ p ∈ S, G p = 0 := by
    intro G hG h0
    refine hC g d e h S Γ hS hpre G (fun p hp => (hG p hp).restrictScalars)
      ⟨p0.1, σ, (hBall_17 _ hw0).continuousAt, ?_⟩
    filter_upwards [isOpenInProof_33.mem_nhds hw0] with w hw
    exact ⟨hmem w hw, h0 w hw⟩
  by_cases h1 : ∀ w ∈ Metric.ball p0.1 r, F (w, σ w) = 0
  · exact Or.inl (cardBound F (fun p hp => (hF p hp).1) h1)
  · right
    push Not at h1
    obtain ⟨w1Impl, hw1, hNeInProof⟩ := h1
    have logHeightLeFinrank : (fun w => F' (w, σ w)) =ᶠ[𝓝 w1Impl] 0 := by
      filter_upwards [(hcomp F (fun p hp => (hF p hp).1) w1Impl hw1).continuousAt.eventually_ne hNeInProof,
        isOpenInProof_33.mem_nhds hw1] with w hw hwB
      exact (mul_eq_zero.1 (hF _ (hmem w hwB)).2.2).resolve_left hw
    exact cardBound F' (fun p hp => (hF p hp).2.1) fun w hw =>
      (hcomp F' fun p hp => (hF p hp).2.1).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected hw1 logHeightLeFinrank hw

end PureShimura.MonodromyFramework
