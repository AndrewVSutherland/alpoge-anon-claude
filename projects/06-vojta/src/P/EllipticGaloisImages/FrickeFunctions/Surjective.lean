module
public import P.EllipticGaloisImages.FrickeFunctions.ModularFormDenomEq
public import P.EllipticGaloisImages.FrickeFunctions.HasDerivAtGtModularForm
public import P.EllipticGaloisImages.FrickeFunctions.PiPosPiLeFour

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma ofComplexIdentity_13 (τ : ℍ) : modularFormDiscriminant (ofComplex (τ : ℂ)) = modularFormDiscriminant τ := by
  rw [ofComplex_apply]

private lemma analyticOnNhdGtOfComplex_3 :
    AnalyticOnNhd ℂ (fun z : ℂ => modularFormDiscriminant (ofComplex z)) {z : ℂ | 0 < z.im} := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_upperHalfPlaneSet
  exact (hasDerivAtGtOfComplex ⟨z, hz⟩).differentiableAt.differentiableWithinAt

private lemma rLtLog (r : ℝ) : ∃ τ : ℍ, r < log⁺ ‖modularFormDiscriminant τ‖ := by
  set t : ℝ := max 1 (|r| + 101) with ht
  have ht1Impl : 1 ≤ t := le_max_left _ _
  have ht2Impl : |r| + 101 ≤ t := le_max_right _ _
  have hpos : 0 < (Complex.I * t).im := by simp; linarith
  let τ : ℍ := ⟨Complex.I * t, hpos⟩
  have hfd : τ ∈ ModularGroup.fd := by
    refine ⟨?_, ?_⟩
    · change 1 ≤ normSq (Complex.I * t)
      rw [normSq_mul, normSq_I, normSq_ofReal]
      nlinarith
    · change |(Complex.I * t).re| ≤ 1 / 2
      simp
  have himImpl : τ.im = t := by
    change (Complex.I * t).im = t
    simp
  have h := piPosPiLeFour τ hfd
  rw [himImpl] at h
  have hπ : 1 ≤ 2 * π := by linarith [pi_gt_three]
  refine ⟨τ, ?_⟩
  have h1 := (abs_le.1 h).1
  have h2 : t ≤ 2 * π * t := by nlinarith
  linarith [le_abs_self r]

private lemma isOpenRange_2 : IsOpen (Set.range modularFormDiscriminant) := by
  have hU : IsPreconnected {z : ℂ | 0 < z.im} :=
    (convex_halfSpace_im_gt 0).isPreconnected
  rcases analyticOnNhdGtOfComplex_3.is_constant_or_isOpen hU with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨τ, hτ⟩ := rLtLog (log⁺ ‖w‖)
    have := hw τ τ.im_pos
    rw [ofComplexIdentity_13] at this
    rw [this] at hτ
    exact lt_irrefl _ hτ
  · have himage : (fun z : ℂ => modularFormDiscriminant (ofComplex z)) '' {z : ℂ | 0 < z.im} = Set.range modularFormDiscriminant := by
      ext w
      constructor
      · rintro ⟨z, -, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨τ, rfl⟩
        exact ⟨τ, τ.im_pos, ofComplexIdentity_13 τ⟩
    rw [← himage]
    exact h _ subset_rfl isOpen_upperHalfPlaneSet
private lemma isClosedRange_4 : IsClosed (Set.range modularFormDiscriminant) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  obtain ⟨x, hxS, hxw⟩ := mem_closure_iff_seq_limit.1 hw
  choose τ hτ using hxS
  choose g hg using fun n => ModularGroup.exists_smul_mem_fd (τ n)
  set σ : ℕ → ℍ := fun n => g n • τ n with hσ
  have hOneLeAlgebraMap : ∀ n, modularFormDiscriminant (σ n) = x n := fun n => by rw [hσ, modularFormDenomEq, hτ]
  obtain ⟨B, hB⟩ := hxw.norm.bddAbove_range
  have hxB : ∀ n, ‖x n‖ ≤ B := fun n => hB ⟨n, rfl⟩
  set C : ℝ := log⁺ B + 100 with hC
  have hC0Impl : 0 ≤ C := by have := posLog_nonneg (x := B); linarith
  have hπ : 1 ≤ 2 * π := by linarith [pi_gt_three]
  have him_le : ∀ n, (σ n).im ≤ C := fun n => by
    have h := (abs_le.1 (piPosPiLeFour (σ n) (hg n))).1
    have differentiableOnEqExp : log⁺ ‖modularFormDiscriminant (σ n)‖ ≤ log⁺ B := by
      rw [hOneLeAlgebraMap]
      exact posLog_le_posLog (by linarith [norm_nonneg (x n)]) (hxB n)
    have hpos := (σ n).im_pos
    have h2 : (σ n).im ≤ 2 * π * (σ n).im := by nlinarith
    linarith
  have him_ge : ∀ n, 1 / 2 ≤ (σ n).im := fun n => by
    have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd (hg n)
    have hpos := (σ n).im_pos
    nlinarith
  have hmem : ∀ n, (σ n : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 / 2 + C) := fun n => by
    rw [mem_closedBall_zero_iff]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have hreImpl := (hg n).2
    have hByIdentity_7 : |(σ n : ℂ).re| ≤ 1 / 2 := hreImpl
    have hOneBound_46 : |(σ n : ℂ).im| ≤ C := by
      change |(σ n).im| ≤ C
      rw [abs_of_pos (σ n).im_pos]
      exact him_le n
    linarith
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hmem
  have ha : 1 / 2 ≤ a.im :=
    ge_of_tendsto ((Complex.continuous_im.tendsto a).comp hlim)
      (Eventually.of_forall fun n => him_ge (φ n))
  let τ₀ : ℍ := ⟨a, by linarith⟩
  have h₁ : Tendsto (fun n => modularFormDiscriminant (σ (φ n))) atTop (𝓝 (modularFormDiscriminant τ₀)) := by
    have hc := (hasDerivAtGtOfComplex τ₀).continuousAt.tendsto.comp hlim
    simpa only [Function.comp_def, ofComplexIdentity_13] using hc
  have h₂ : Tendsto (fun n => modularFormDiscriminant (σ (φ n))) atTop (𝓝 w) := by
    simpa only [Function.comp_def, hOneLeAlgebraMap] using hxw.comp hφ.tendsto_atTop
  exact ⟨τ₀, tendsto_nhds_unique h₁ h₂⟩

theorem surjectiveInProof_14 : Function.Surjective modularFormDiscriminant :=
  Set.range_eq_univ.1 (IsClopen.eq_univ ⟨isClosedRange_4, isOpenRange_2⟩
    (Set.range_nonempty modularFormDiscriminant))

end Corollaries
