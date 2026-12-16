import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.ContinuousOfTsupportExistsLtSubsetTheory

variable {n : ℕ}

private def spaceInProof_26 (u : Space n) : (Space n →L[ℝ] Space n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ u).comp (ContinuousLinearMap.apply ℝ (Space n →L[ℝ] ℝ) u)

private def spaceInProof_24 : (Space n →L[ℝ] Space n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (4 : ℝ)⁻¹ • ∑ j, (spaceInProof_26 (tendstoGtAtTop_3 j) + spaceInProof_26 (I • tendstoGtAtTop_3 j))

private theorem fderivEqSpace_2 (f : Space n → ℝ) (y : Space n) :
    fderivInProof_6 f y = spaceInProof_24 (fderiv ℝ (fderiv ℝ f) y) := by
  have h : ∀ j, fderivInProof f y (tendstoGtAtTop_3 j) = (fderiv ℝ (fderiv ℝ f) y (tendstoGtAtTop_3 j) (tendstoGtAtTop_3 j) +
      fderiv ℝ (fderiv ℝ f) y (I • tendstoGtAtTop_3 j) (I • tendstoGtAtTop_3 j)) / 4 := fun j => rfl
  simp only [fderivInProof_6, h, spaceInProof_24, FunLike.coe_smul, FunLike.coe_sum, FunLike.coe_add,
    Pi.smul_apply, Finset.sum_apply, Pi.add_apply, spaceInProof_26, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem continuousGtAdd_4 {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ρ : Space n → ℝ} (continuousInProof_99 : Continuous ρ) {K : Space n → H} {W : Set (Space n)} (hW : IsOpen W)
    (hK : ContinuousOn K W) {x : Space n} {s : ℝ} (hx : ∀ ζ ∈ tsupport ρ, x + s • ζ ∈ W) :
    Continuous (fun ζ => ρ ζ • K (x + s • ζ)) := by
  apply continuous_of_tsupport
  intro ζ hζ
  have hζ' : ζ ∈ tsupport ρ := tsupport_smul_subset_left _ _ hζ
  apply ContinuousAt.smul continuousInProof_99.continuousAt
  exact ContinuousAt.comp (f := fun ζ => x + s • ζ) (g := K)
    (hK.continuousAt (hW.mem_nhds (hx ζ hζ'))) (by fun_prop)

private theorem hasFDerivAtGtFderiv_6 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ρ : Space n → ℝ} (continuousInProof_99 : Continuous ρ) (hasCompactSupportInProof_7 : HasCompactSupport ρ) {G : Space n → F}
    {W : Set (Space n)} (hW : IsOpen W) (hG : ContDiffOn ℝ 1 G W) {s δ : ℝ} {z : Space n} (hδ : 0 < δ)
    (hsub : ∀ x ∈ closedBall z δ, ∀ ζ ∈ tsupport ρ, x + s • ζ ∈ W) :
    HasFDerivAt (fun x => ∫ ζ, ρ ζ • G (x + s • ζ)) (∫ ζ, ρ ζ • fderiv ℝ G (z + s • ζ)) z := by
  have hKc : IsCompact (tsupport ρ) := hasCompactSupportInProof_7
  have hLc : IsCompact ((fun p : Space n × Space n => p.1 + s • p.2) '' (closedBall z δ ×ˢ tsupport ρ)) :=
    ((isCompact_closedBall z δ).prod hKc).image (by fun_prop)
  have subringMembership_2 : (fun p : Space n × Space n => p.1 + s • p.2) '' (closedBall z δ ×ˢ tsupport ρ) ⊆ W := by
    rintro _ ⟨⟨x, ζ⟩, ⟨hx, hζ⟩, rfl⟩
    exact hsub x hx ζ hζ
  have hG' : ContinuousOn (fderiv ℝ G) W := hG.continuousOn_fderiv_of_isOpen hW le_rfl
  obtain ⟨B, hB⟩ := hLc.exists_bound_of_continuousOn (hG'.mono subringMembership_2)
  have hdiff : ∀ y ∈ W, HasFDerivAt G (fderiv ℝ G y) y := fun y hy =>
    (((hG.differentiableOn one_ne_zero) y hy).differentiableAt (hW.mem_nhds hy)).hasFDerivAt
  have hz : ∀ ζ ∈ tsupport ρ, z + s • ζ ∈ W := fun ζ hζ => hsub z (mem_closedBall_self hδ.le) ζ hζ
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball z δ) (bound := fun ζ => ‖ρ ζ‖ * B)
    (F' := fun x ζ => ρ ζ • fderiv ℝ G (x + s • ζ)) (ball_mem_nhds z hδ) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [ball_mem_nhds z hδ] with x hx
    exact (continuousGtAdd_4 continuousInProof_99 hW hG.continuousOn
      (fun ζ hζ => hsub x (ball_subset_closedBall hx) ζ hζ)).aestronglyMeasurable
  · exact (continuousGtAdd_4 continuousInProof_99 hW hG.continuousOn hz).integrable_of_hasCompactSupport
      (hasCompactSupportInProof_7.smul_right (f' := fun ζ => G (z + s • ζ)))
  · exact (continuousGtAdd_4 continuousInProof_99 hW hG' hz).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun ζ x hx => ?_)
    rw [norm_smul]
    by_cases hζ : ζ ∈ tsupport ρ
    · exact mul_le_mul_of_nonneg_left (hB _ ⟨(x, ζ), ⟨ball_subset_closedBall hx, hζ⟩, rfl⟩) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hζ]
      simp
  · exact (continuousInProof_99.integrable_of_hasCompactSupport hasCompactSupportInProof_7).norm.mul_const B
  · refine Filter.Eventually.of_forall (fun ζ x hx => ?_)
    by_cases hζ : ζ ∈ tsupport ρ
    · have h1 := (hdiff _ (hsub x (ball_subset_closedBall hx) ζ hζ)).comp x
        ((hasFDerivAt_id x).add_const (s • ζ))
      have h2 := h1.const_smul (ρ ζ)
      rw [ContinuousLinearMap.comp_id] at h2
      exact h2
    · have h0 : ρ ζ = 0 := image_eq_zero_of_notMem_tsupport hζ
      simp only [h0, zero_smul]
      exact hasFDerivAt_const _ _

theorem continuousOnFderiv {n : ℕ} {v : Space n → ℝ} {U : Set (Space n)} (hU : IsOpen U)
    (hvImpl : ∀ x ∈ U, ContDiffAt ℝ 2 v x) : ContinuousOn (fderivInProof_6 v) U := by
  have hv2Impl : ContDiffOn ℝ 2 v U := fun x hx => (hvImpl x hx).contDiffWithinAt
  have h : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U :=
    (hv2Impl.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl
  have : fderivInProof_6 v = fun y => spaceInProof_24 (fderiv ℝ (fderiv ℝ v) y) := funext (fderivEqSpace_2 v)
  rw [this]
  exact spaceInProof_24.continuous.comp_continuousOn h

private theorem hasCompactSupportInProof_3 {ρ : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) : HasCompactSupport ρ :=
  (isCompact_closedBall (0 : Space n) 1).of_isClosed_subset (isClosed_tsupport ρ)
    (hρ.2.2.1.trans ball_subset_closedBall)

theorem fderivIdentity_29 {n : ℕ} {ρ : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) {v : Space n → ℝ} {z : Space n}
    {s : ℝ} (hs : 0 < s) (hvImpl : ∀ x ∈ ball z s, ContDiffAt ℝ 2 v x) :
    fderivInProof_6 (arithmeticHyperbolic ρ s v) z = arithmeticHyperbolic ρ s (fderivInProof_6 v) z := by
  have continuousInProof_99 : Continuous ρ := hρ.1.continuous
  have hasCompactSupportInProof_7 : HasCompactSupport ρ := hasCompactSupportInProof_3 hρ
  obtain ⟨r', hMaxEqMaxLt, hr'⟩ := exists_lt_subset_ball (isClosed_tsupport ρ) hρ.2.2.1
  set δ := s * (1 - r') / 2 with hAddIdentity_8
  have hδ : 0 < δ := by
    have : 0 < 1 - r' := by linarith
    positivity
  have hTsupportEqBy : ∀ x ∈ closedBall z (2 * δ), ∀ ζ ∈ tsupport ρ, x + s • ζ ∈ ball z s := by
    intro x hx ζ hζ
    have h1 : ‖ζ‖ < r' := mem_ball_zero_iff.mp (hr' hζ)
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_ball, dist_eq_norm]
    calc ‖x + s • ζ - z‖ = ‖(x - z) + s • ζ‖ := by congr 1; abel
      _ ≤ ‖x - z‖ + ‖s • ζ‖ := norm_add_le _ _
      _ = ‖x - z‖ + s * ‖ζ‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      _ < s := by nlinarith
  have hv2Impl : ContDiffOn ℝ 2 v (ball z s) := fun x hx => (hvImpl x hx).contDiffWithinAt
  have hv1 : ContDiffOn ℝ 1 v (ball z s) := hv2Impl.of_le (by norm_num)
  have hDv : ContDiffOn ℝ 1 (fderiv ℝ v) (ball z s) := hv2Impl.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hOneBound_24 : ∀ x ∈ ball z δ,
      HasFDerivAt (arithmeticHyperbolic ρ s v) (∫ ζ, ρ ζ • fderiv ℝ v (x + s • ζ)) x := by
    intro x hx
    refine hasFDerivAtGtFderiv_6 continuousInProof_99 hasCompactSupportInProof_7 isOpen_ball hv1 hδ (z := x) (fun x' hx' ζ hζ => hTsupportEqBy x' ?_ ζ hζ)
    rw [mem_closedBall] at hx' ⊢
    have := dist_triangle x' x z
    rw [mem_ball] at hx
    linarith
  have hfd : fderiv ℝ (arithmeticHyperbolic ρ s v) =ᶠ[𝓝 z] fun x => ∫ ζ, ρ ζ • fderiv ℝ v (x + s • ζ) := by
    filter_upwards [ball_mem_nhds z hδ] with x hx using (hOneBound_24 x hx).fderiv
  have hOneBound_31 := hasFDerivAtGtFderiv_6 continuousInProof_99 hasCompactSupportInProof_7 isOpen_ball hDv hδ (z := z)
    (fun x' hx' ζ hζ => hTsupportEqBy x' (closedBall_subset_closedBall (by linarith) hx') ζ hζ)
  have h2 : fderiv ℝ (fderiv ℝ (arithmeticHyperbolic ρ s v)) z =
      ∫ ζ, ρ ζ • fderiv ℝ (fderiv ℝ v) (z + s • ζ) := by
    rw [hfd.fderiv_eq]
    exact hOneBound_31.fderiv
  have hD2Impl : ContinuousOn (fderiv ℝ (fderiv ℝ v)) (ball z s) :=
    hDv.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hint : Integrable (fun ζ => ρ ζ • fderiv ℝ (fderiv ℝ v) (z + s • ζ)) :=
    (continuousGtAdd_4 continuousInProof_99 isOpen_ball hD2Impl
      (fun ζ hζ => hTsupportEqBy z (mem_closedBall_self (by linarith)) ζ hζ)).integrable_of_hasCompactSupport
      (hasCompactSupportInProof_7.smul_right (f' := fun ζ => fderiv ℝ (fderiv ℝ v) (z + s • ζ)))
  rw [fderivEqSpace_2, h2, ← spaceInProof_24.integral_comp_comm hint]
  simp only [map_smul, ← fderivEqSpace_2, smul_eq_mul]
  rfl

private theorem volumeIdentity_12 (g : Space n → ENNReal) (z : Space n) {s : ℝ} (hs : 0 < s) :
    volume (ball z s) * ∫⁻ ζ in ball (0 : Space n) 1, g (z + s • ζ) =
      volume (ball (0 : Space n) 1) * ∫⁻ x in ball z s, g x := by
  set T : Space n → Space n := fun ζ => z + s • ζ with hTdef
  have hT : MeasurableEmbedding T :=
    ((MeasurableEquiv.smul₀ s hs.ne').trans (MeasurableEquiv.addLeft z)).measurableEmbedding
  set c := ENNReal.ofReal |(s ^ Module.finrank ℝ (Space n))⁻¹|
  have hmapImpl : Measure.map T volume = c • volume := by
    have : T = (fun x => z + x) ∘ (fun ζ => s • ζ) := rfl
    rw [this, ← Measure.map_map (measurable_const_add z) (measurable_const_smul s),
      Measure.map_addHaar_smul volume hs.ne', Measure.map_smul, (measurePreserving_add_left volume z).map_eq]
    exact (measurable_const_add z).aemeasurable
  have hpre : T ⁻¹' ball z s = ball 0 1 := by
    ext ζ
    simp only [T, mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs]
    exact mul_lt_iff_lt_one_right hs
  have hI : ∫⁻ ζ in ball (0 : Space n) 1, g (z + s • ζ) = c * ∫⁻ x in ball z s, g x := by
    rw [← hpre, ← hT.lintegral_map, ← hT.restrict_map, hmapImpl, Measure.restrict_smul, lintegral_smul_measure]
    rfl
  have hV : volume (ball (0 : Space n) 1) = c * volume (ball z s) := by
    rw [← hpre, ← hT.map_apply, hmapImpl]
    rfl
  rw [hI, hV]
  ring

theorem ballBound_4 {n : ℕ} {ρ : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ (v : Space n → ℝ) (z : Space n) (s : ℝ), 0 < s →
      (∀ x ∈ ball z s, ContDiffAt ℝ 2 v x) → (∀ x ∈ ball z s, 0 ≤ fderivInProof_6 v x) →
        ENNReal.ofReal (fderivInProof_6 (arithmeticHyperbolic ρ s v) z) * volume (ball z s) ≤
          C * ∫⁻ x in ball z s, ENNReal.ofReal (fderivInProof_6 v x) := by
  have continuousInProof_99 : Continuous ρ := hρ.1.continuous
  have hasCompactSupportInProof_7 : HasCompactSupport ρ := hasCompactSupportInProof_3 hρ
  obtain ⟨M, hM⟩ := continuousInProof_99.bounded_above_of_compact_support hasCompactSupportInProof_7
  refine ⟨ENNReal.ofReal M * volume (ball (0 : Space n) 1),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne, ?_⟩
  intro v z s hs hvImpl htrImpl
  rw [fderivIdentity_29 hρ hs hvImpl]
  have hsupp : ∀ ζ ∈ tsupport ρ, z + s • ζ ∈ ball z s := by
    intro ζ hζ
    have h1 : ζ ∈ ball (0 : Space n) 1 := hρ.2.2.1 hζ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    rw [mem_ball_zero_iff] at h1
    nlinarith [norm_nonneg ζ]
  have hinImpl : ∀ ζ, ρ ζ ≠ 0 → ζ ∈ ball (0 : Space n) 1 ∧ z + s • ζ ∈ ball z s := fun ζ hζ =>
    ⟨hρ.2.2.1 (subset_tsupport _ hζ), hsupp ζ (subset_tsupport _ hζ)⟩
  have hnn : ∀ ζ, 0 ≤ ρ ζ * fderivInProof_6 v (z + s • ζ) := by
    intro ζ
    by_cases hζ : ρ ζ = 0
    · simp [hζ]
    · exact mul_nonneg (hρ.2.1 ζ) (htrImpl _ (hinImpl ζ hζ).2)
  have hcont : ContinuousOn (fderivInProof_6 v) (ball z s) := continuousOnFderiv isOpen_ball hvImpl
  have hint : Integrable (fun ζ => ρ ζ * fderivInProof_6 v (z + s • ζ)) := by
    have := (continuousGtAdd_4 continuousInProof_99 isOpen_ball hcont hsupp).integrable_of_hasCompactSupport (μ := volume)
      (hasCompactSupportInProof_7.smul_right (f' := fun ζ => fderivInProof_6 v (z + s • ζ)))
    simpa [smul_eq_mul] using this
  have key1Impl : ENNReal.ofReal (arithmeticHyperbolic ρ s (fderivInProof_6 v) z) ≤
      ENNReal.ofReal M * ∫⁻ ζ in ball (0 : Space n) 1, ENNReal.ofReal (fderivInProof_6 v (z + s • ζ)) := by
    rw [arithmeticHyperbolic, ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun ζ => ?_
    by_cases hζ : ρ ζ = 0
    · simp [hζ]
    · obtain ⟨h1, h2⟩ := hinImpl ζ hζ
      rw [indicator_of_mem h1]
      have hM0Impl : 0 ≤ M := (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hM ζ) |>.trans' (hρ.2.1 ζ)
      rw [← ENNReal.ofReal_mul hM0Impl]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (htrImpl _ h2))
      exact (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hM ζ)
  calc ENNReal.ofReal (arithmeticHyperbolic ρ s (fderivInProof_6 v) z) * volume (ball z s)
      ≤ ENNReal.ofReal M * (∫⁻ ζ in ball (0 : Space n) 1, ENNReal.ofReal (fderivInProof_6 v (z + s • ζ))) *
          volume (ball z s) := by gcongr
    _ = ENNReal.ofReal M * (volume (ball z s) *
          ∫⁻ ζ in ball (0 : Space n) 1, ENNReal.ofReal (fderivInProof_6 v (z + s • ζ))) := by ring
    _ = ENNReal.ofReal M * volume (ball (0 : Space n) 1) *
          ∫⁻ x in ball z s, ENNReal.ofReal (fderivInProof_6 v x) := by
      rw [volumeIdentity_12 (fun x => ENNReal.ofReal (fderivInProof_6 v x)) z hs]
      ring

end Arithmetic.Hyperbolic.ContinuousOfTsupportExistsLtSubsetTheory
