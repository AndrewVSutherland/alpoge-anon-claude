import P.PureShimuraVarieties.LieLattices.BallX

set_option autoImplicit false
noncomputable section
namespace PureShimura.N.ThickeningClosedBallGeneralizedTheory
open Matrix Complex Filter Topology PureShimura.Dt Metric

theorem valuationLePow : AnalyticOnNhdMetricCondition := fun _ a => a.valuationLePow.imp fun _ h _ ⟨t, ht, x, hx, e⟩ => ⟨t, ht, x, hx, e, h t ht x hx _ e⟩

theorem hsRange : AnalyticOnNhdMetricCondition_2 := fun D M κ _ θ 𝒯 _ _ B a x₀ h => by
  obtain ⟨Θ, analyticAtGtPolynomial, -, specCommRingCat_9, h0, e⟩ := B.ext a
  obtain ⟨u, v, hu, hvImpl, injectiveIdentity, mvPolynomialInProof_9, s⟩ := generalized_tube_lemma (isCompact_closedBall (0 : Fin a.m → ℂ) 1)
    (isCompact_singleton (x := D.co D.y₀ x₀)) (isOpen_analyticAt ℂ Θ) fun p m => analyticAtGtPolynomial p ⟨m.1, x₀, h, m.2.symm⟩
  obtain ⟨δ, d0, d⟩ := (isCompact_closedBall (0 : Fin a.m → ℂ) 1).exists_thickening_subset_open hu injectiveIdentity
  rw [thickening_closedBall d0 zero_le_one] at d
  obtain ⟨δ', hslInProof, d'⟩ := Metric.isOpen_iff.1 hvImpl _ (mvPolynomialInProof_9 rfl)
  have c : ∀ᶠ η : ℝ in 𝓝 0, Real.exp (Real.pi * η / M) < δ + 1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using d0)
  obtain ⟨η, ⟨c1, c2, c3Impl⟩, hValuePos_3⟩ := (((c.and ((gt_mem_nhds hslInProof).and (gt_mem_nhds h0))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  exact ⟨η, hValuePos_3, Θ, fun p m => s ⟨d (ball_subset_ball c1.le m.1), d' (ball_subset_ball c2.le m.2)⟩,
    (e x₀ h).mono fun x k z y hz => k z y fun j => (neg_lt_neg c3Impl).trans (hz j)⟩

end PureShimura.N.ThickeningClosedBallGeneralizedTheory
