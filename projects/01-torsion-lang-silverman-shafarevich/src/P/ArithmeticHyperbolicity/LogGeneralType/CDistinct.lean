import P.ArithmeticHyperbolicity.LogGeneralType.Pair

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic.Hyperbolic.Log.MemCodiscreteWithinExtractZerosTheory

variable {M : ℕ}

theorem vMemS_2 {S : Set (Space M)} (hS0 : (0 : Space M) ∉ S)
    (hSMembership_2 : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) {u v : Space M} (hu : u ∈ S) (hvImpl : v ≠ 0)
    (huv : ∀ i j, u i * v j = u j * v i) : v ∈ S := by
  have hu0 : u ≠ 0 := fun h => hS0 (h ▸ hu)
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra hallImpl
    exact hu0 (funext fun i => not_not.1 fun h => hallImpl ⟨i, h⟩)
  have hviImpl : v i ≠ 0 := by
    intro hviImpl
    apply hvImpl
    funext j
    have h := huv i j
    rw [hviImpl, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_left hi
  have heq : v = (v i / u i) • u := by
    funext j
    have h := huv i j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination h
  rw [heq]
  exact hSMembership_2 u hu _ (div_ne_zero hviImpl hi)

theorem cDistinct_3 {S : Set (Space M)} (hS0 : (0 : Space M) ∉ S)
    (hSMembership_2 : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) {F : ℂ → Space M}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (flatAlgebraMap : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ insert 0 S)
    (hloc : ∀ z ∈ ball (0 : ℂ) 1, ∃ E : ℂ → Space M, ContinuousAt E z ∧ E z ∈ S ∧
      ∀ᶠ ζ in 𝓝 z, ∀ i j, E ζ i * F ζ j = E ζ j * F ζ i) (h0 : F 0 ≠ 0)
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
  have hLogGt : ∀ z ∈ ball (0 : ℂ) r,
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
    have hzUImpl : z ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hz
    obtain ⟨E, hEcImpl, hESImpl, hValueIdentity_6⟩ := hloc z (hsub hzUImpl)
    have hgcImpl : ContinuousAt g z := (hga z hzUImpl).continuousAt
    have logHeightLeFinrank : ∀ i j, ∀ᶠ z' in 𝓝[≠] z, E z' i * g z' j - E z' j * g z' i = 0 := by
      intro i j
      filter_upwards [hLogGt z hz, nhdsWithin_le_nhds hValueIdentity_6] with z' hz' hrel
      obtain ⟨he, hNeInProof, -⟩ := hz'
      have hP : P z' ≠ 0 := fun hP => hNeInProof (by rw [he, hP, zero_smul])
      have h1 := hrel i j
      rw [he] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      have h2 : P z' * (E z' i * g z' j - E z' j * g z' i) = 0 := by linear_combination h1
      exact (mul_eq_zero.1 h2).resolve_left hP
    refine vMemS_2 hS0 hSMembership_2 hESImpl (hgne ⟨z, hzUImpl⟩) fun i j => ?_
    have hc : ContinuousAt (fun z' => E z' i * g z' j - E z' j * g z' i) z := by
      have hEi : ContinuousAt (fun z' => E z' i) z := (continuous_apply i).continuousAt.comp hEcImpl
      have hDenEqOne : ContinuousAt (fun z' => E z' j) z := (continuous_apply j).continuousAt.comp hEcImpl
      have hgi : ContinuousAt (fun z' => g z' i) z := (continuous_apply i).continuousAt.comp hgcImpl
      have hgjImpl : ContinuousAt (fun z' => g z' j) z := (continuous_apply j).continuousAt.comp hgcImpl
      exact (hEi.mul hgjImpl).sub (hDenEqOne.mul hgi)
    have hT : Tendsto (fun z' => E z' i * g z' j - E z' j * g z' i) (𝓝[≠] z) (𝓝 0) :=
      tendsto_const_nhds.congr' (EventuallyEq.symm (logHeightLeFinrank i j))
    have := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hT
    exact sub_eq_zero.1 this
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
      filter_upwards [hLogGt z hz, hgi] with z' hz' hMulIdentity_64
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

end Arithmetic.Hyperbolic.Log.MemCodiscreteWithinExtractZerosTheory
