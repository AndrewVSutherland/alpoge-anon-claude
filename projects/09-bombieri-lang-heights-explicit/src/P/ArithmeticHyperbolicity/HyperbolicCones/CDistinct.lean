import P.ArithmeticHyperbolicity.HyperbolicCones.Chain

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic.Hyperbolic.TopologicalSpaceIsCoveringMapOn

variable {N M : ℕ}

theorem cDistinct_3 {S : Set (Space M)} (hS : IsClosedInsertCondition S) {F : ℂ → Space M}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (flatAlgebraMap : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ insert 0 S) (h0 : F 0 ≠ 0)
    {r : ℝ} (hr1 : r < 1) :
    ∃ G : ℂ → Space M, DifferentiableOn ℂ G (ball 0 r) ∧ (∀ z ∈ ball (0 : ℂ) r, G z ∈ S) ∧
      ∀ z ∈ ball (0 : ℂ) r, F z ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ G z = c • F z := by
  have hFa : AnalyticOnNhd ℂ F (ball 0 1) := hF.analyticOnNhd isOpen_ball
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hnz : ∀ u ∈ ball (0 : ℂ) 1, ∀ᶠ z in 𝓝[≠] u, F z ≠ 0 := by
    intro u hu
    refine (hFa u hu).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun logHeightLeFinrank => h0 ?_
    exact hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 1).isPreconnected hu logHeightLeFinrank
      (mem_ball_self one_pos)
  have hMeromorphicAtGt : MeromorphicOn F (closedBall 0 r) := fun z hz => (hFa z (hsub hz)).meromorphicAt
  have htop : ∀ u : closedBall (0 : ℂ) r, meromorphicOrderAt F u ≠ ⊤ := by
    intro u htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    obtain ⟨z, hz⟩ := (htop.and (hnz u (hsub u.2))).exists
    exact hz.2 hz.1
  obtain ⟨g, hga, hgne, hgeqImpl⟩ := hMeromorphicAtGt.extract_zeros_poles htop
    ((MeromorphicOn.divisor F (closedBall 0 r)).finiteSupport (isCompact_closedBall 0 r))
  set P : ℂ → ℂ := ∏ᶠ u, (fun x => x - u) ^ MeromorphicOn.divisor F (closedBall (0 : ℂ) r) u
  have hloc : ∀ z ∈ ball (0 : ℂ) r,
      ∀ᶠ z' in 𝓝[≠] z, F z' = P z' • g z' ∧ F z' ≠ 0 ∧ F z' ∈ insert 0 S := by
    intro z hz
    have hzUImpl := ball_subset_closedBall hz
    have h1 := (mem_codiscreteWithin.1 hgeqImpl) z hzUImpl
    rw [disjoint_principal_right] at h1
    have h2 : ∀ᶠ z' in 𝓝[≠] z, z' ∈ ball (0 : ℂ) r := nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)
    filter_upwards [h1, h2, hnz z (hsub hzUImpl)] with z' h1Impl h2' h3Impl
    refine ⟨?_, h3Impl, flatAlgebraMap z' (hsub (ball_subset_closedBall h2'))⟩
    by_contra hNeInProof
    exact h1Impl ⟨ball_subset_closedBall h2', hNeInProof⟩
  refine ⟨g, fun z hz =>
    (hga z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · intro z hz
    have logHeightLeFinrank : ∀ᶠ z' in 𝓝[≠] z, g z' ∈ insert 0 S := by
      filter_upwards [hloc z hz] with z' hz'
      obtain ⟨he, hNeInProof, hinImpl⟩ := hz'
      have hP : P z' ≠ 0 := fun hP => hNeInProof (by rw [he, hP, zero_smul])
      have := hS.2.2 _ (hinImpl.resolve_left hNeInProof) (P z')⁻¹ (inv_ne_zero hP)
      rw [he, smul_smul, inv_mul_cancel₀ hP, one_smul] at this
      exact Or.inr this
    have hclImpl : g z ∈ insert 0 S := hS.2.1.mem_of_tendsto
      ((hga z (ball_subset_closedBall hz)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) logHeightLeFinrank
    exact hclImpl.resolve_left (hgne ⟨z, ball_subset_closedBall hz⟩)
  · intro z hz hFMemDep
    have hzUImpl : z ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hz
    obtain ⟨i, hi⟩ : ∃ i, g z i ≠ 0 := by
      by_contra hallImpl
      exact hgne ⟨z, hzUImpl⟩ (funext fun i => not_not.1 fun h => hallImpl ⟨i, h⟩)
    have hgcImpl : ContinuousAt g z := (hga z hzUImpl).continuousAt
    have hFc : ContinuousAt F z := (hFa z (hsub hzUImpl)).continuousAt
    have hContinuousAtEqContinuousApply : ContinuousAt (fun z' => g z' i) z := (continuous_apply i).continuousAt.comp hgcImpl
    have hContinuousAtEqContinuousApply_2 : ContinuousAt (fun z' => F z' i) z := (continuous_apply i).continuousAt.comp hFc
    have hgi : ∀ᶠ z' in 𝓝[≠] z, g z' i ≠ 0 := nhdsWithin_le_nhds (hContinuousAtEqContinuousApply.eventually_ne hi)
    set μ : ℂ := F z i / g z i with fractionalIdeal_5
    have hT : Tendsto (fun z' => (F z' i / g z' i) • g z') (𝓝[≠] z) (𝓝 (μ • g z)) :=
      ((hContinuousAtEqContinuousApply_2.div hContinuousAtEqContinuousApply hi).smul hgcImpl).tendsto.mono_left nhdsWithin_le_nhds
    have hT' : Tendsto F (𝓝[≠] z) (𝓝 (μ • g z)) := by
      refine Tendsto.congr' ?_ hT
      filter_upwards [hloc z hz, hgi] with z' hz' hMulIdentity_64
      have he := hz'.1
      have h1 : F z' i = P z' * g z' i := by rw [he]; rfl
      show (F z' i / g z' i) • g z' = F z'
      rw [h1, mul_div_assoc, div_self hMulIdentity_64, mul_one, he]
    have hFeqImpl : F z = μ • g z :=
      tendsto_nhds_unique (hFc.tendsto.mono_left nhdsWithin_le_nhds) hT'
    have hμ : μ ≠ 0 := by
      intro hμ
      apply hFMemDep
      rw [hFeqImpl, hμ, zero_smul]
    exact ⟨μ⁻¹, inv_ne_zero hμ, by rw [hFeqImpl, smul_smul, inv_mul_cancel₀ hμ, one_smul]⟩

end Arithmetic.Hyperbolic.TopologicalSpaceIsCoveringMapOn
