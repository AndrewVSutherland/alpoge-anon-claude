import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic

variable {n : ℕ}

private lemma ContDiffTsupportCondition.integrableInProof {ρ : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) : Integrable ρ :=
  hρ.1.continuous.integrable_of_hasCompactSupport
    ((isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall))

private lemma ContDiffTsupportCondition.hasCompactSupportInProof {ρ : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) : HasCompactSupport ρ :=
  (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport ρ)
    (hρ.2.2.1.trans ball_subset_closedBall)

private lemma ContDiffTsupportCondition.placeLtOne {ρ : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) {ζ : Space n} (hζ : ρ ζ ≠ 0) :
    ‖ζ‖ < 1 :=
  mem_ball_zero_iff.1 (hρ.2.2.1 (subset_tsupport ρ hζ))

private lemma contDiffGt : ContDiff ℝ ∞ (detIdentity : Space n → ℝ) := by
  unfold detIdentity
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma existsSpace_3 (n : ℕ) : ∃ ρ : Space n → ℝ, ContDiffTsupportCondition ρ := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  set g : Space n → ℝ := fun ζ => φ (detIdentity ζ) with finitePlaceLog_9
  have hg : ContDiff ℝ ∞ g := φ.contDiff.comp contDiffGt
  have hg0 : ∀ ζ, 0 ≤ g ζ := fun ζ => φ.nonneg
  have hsupp : tsupport g ⊆ ball 0 1 := by
    have h1 : Function.support g ⊆ {ζ | detIdentity ζ ≤ 1 / 4} := by
      intro ζ hζ
      have : detIdentity ζ ∈ Function.support φ := hζ
      rw [φ.support_eq, Real.ball_eq_Ioo] at this
      have h2 : detIdentity ζ < 0 + (1 / 4 : ℝ) := this.2
      show detIdentity ζ ≤ 1 / 4
      linarith
    refine (closure_minimal h1 (isClosed_le contDiffGt.continuous continuous_const)).trans ?_
    intro ζ hζ
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 fun i => ?_)
      (by norm_num)
    have hi : ‖ζ i‖ ^ 2 ≤ detIdentity ζ :=
      Finset.single_le_sum (f := fun j => ‖ζ j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have : detIdentity ζ ≤ 1 / 4 := hζ
    nlinarith [norm_nonneg (ζ i)]
  have hgcImpl : HasCompactSupport g := (isCompact_closedBall 0 1).of_isClosed_subset
    (isClosed_tsupport g) (hsupp.trans ball_subset_closedBall)
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgcImpl
  have hpos : 0 < ∫ ζ, g ζ := by
    rw [integral_pos_iff_support_of_nonneg hg0 hgi]
    have hopen : IsOpen (Function.support g) := by
      have : Function.support g = detIdentity ⁻¹' Function.support φ := rfl
      rw [this, φ.support_eq]
      exact isOpen_ball.preimage contDiffGt.continuous
    refine hopen.measure_pos _ ⟨0, ?_⟩
    show φ (detIdentity 0) ≠ 0
    rw [φ.one_of_mem_closedBall (by simpa [detIdentity] using φ.rIn_pos.le)]
    exact one_ne_zero
  refine ⟨fun ζ => (∫ ξ, g ξ)⁻¹ * g ζ, contDiff_const.mul hg,
    fun ζ => mul_nonneg (inv_nonneg.2 hpos.le) (hg0 ζ), tsupport_mul_subset_right.trans hsupp, ?_, ?_⟩
  · rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']
  · intro c ζ hc
    have : detIdentity (c • ζ) = detIdentity ζ := by simp [detIdentity, hc]
    simp only [finitePlaceLog_9, this]

private lemma measurableIndicator {Ω : Set (Space n)} {w : Space n → ℝ} (mvPowerSeriesPderiv : IsOpen Ω)
    (hw : UpperSemicontinuousOn w Ω) : Measurable (Ω.indicator w) := by
  refine measurable_of_restrict_of_restrict_compl mvPowerSeriesPderiv.measurableSet ?_ ?_
  · have : Ω.domRestrict (Ω.indicator w) = Ω.domRestrict w := by
      ext x; exact Set.indicator_of_mem x.2 w
    rw [this]
    exact (upperSemicontinuousOn_iff_restrict.2 hw).measurable
  · have : Ωᶜ.domRestrict (Ω.indicator w) = fun _ => 0 := by
      ext x; exact Set.indicator_of_notMem x.2 w
    rw [this]
    exact measurable_const

private lemma ExpCondition.ptsLeEval {Ω K : Set (Space n)} {w : Space n → ℝ} (mvPowerSeriesPderiv : IsOpen Ω)
    (hw : ExpCondition Ω w) (hK : IsCompact K) (hKInclusion_2 : K ⊆ Ω) : ∃ M, ∀ x ∈ K, |w x| ≤ M := by
  refine hK.induction_on (p := fun t => ∃ M, ∀ x ∈ t, |w x| ≤ M) ⟨0, by simp⟩
    (fun _ _ hst ⟨M, hM⟩ => ⟨M, fun x hx => hM x (hst hx)⟩)
    (fun _ _ ⟨M, hM⟩ ⟨N, hN⟩ => ⟨max M N, fun x hx => hx.elim
      (fun h => (hM x h).trans (le_max_left _ _)) (fun h => (hN x h).trans (le_max_right _ _))⟩) ?_
  intro x hx
  obtain ⟨b, hb⟩ := hw.2 x (hKInclusion_2 hx)
  have hu : ∀ᶠ z in 𝓝 x, w z < w x + 1 := by
    have := hw.1 x (hKInclusion_2 hx) (w x + 1) (by linarith)
    rwa [mvPowerSeriesPderiv.nhdsWithin_eq (hKInclusion_2 hx)] at this
  refine ⟨{z | b ≤ w z ∧ w z < w x + 1}, mem_nhdsWithin_of_mem_nhds (hb.and hu),
    max |b| |w x + 1|, fun z hz => ?_⟩
  rw [abs_le]
  constructor
  · linarith [neg_abs_le b, le_max_left |b| |w x + 1|, hz.1]
  · linarith [le_abs_self (w x + 1), le_max_right |b| |w x + 1|, hz.2]

private lemma ExpCondition.measurableLeEqOn {Ω K : Set (Space n)} {w : Space n → ℝ} (mvPowerSeriesPderiv : IsOpen Ω)
    (hw : ExpCondition Ω w) (hK : IsCompact K) (hKInclusion_2 : K ⊆ Ω) :
    ∃ G : Space n → ℝ, Measurable G ∧ Integrable G ∧ (∃ M, ∀ z, |G z| ≤ M) ∧ EqOn G w K := by
  obtain ⟨M, hM⟩ := hw.ptsLeEval mvPowerSeriesPderiv hK hKInclusion_2
  have monicInProof_33 : Measurable (K.indicator (Ω.indicator w)) :=
    (measurableIndicator mvPowerSeriesPderiv hw.1).indicator hK.measurableSet
  have hbound : ∀ z, |K.indicator (Ω.indicator w) z| ≤ max M 0 := by
    intro z
    by_cases hz : z ∈ K
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hKInclusion_2 hz)]
      exact (hM z hz).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hz, abs_zero]
      exact le_max_right _ _
  refine ⟨K.indicator (Ω.indicator w), monicInProof_33, ?_, ⟨max M 0, hbound⟩, fun z hz => ?_⟩
  · rw [integrable_indicator_iff hK.measurableSet]
    exact Measure.integrableOn_of_bounded hK.measure_lt_top.ne
      (measurableIndicator mvPowerSeriesPderiv hw.1).aestronglyMeasurable (M := M)
      (ae_restrict_of_forall_mem hK.measurableSet fun z hz => by
        rw [Real.norm_eq_abs, Set.indicator_of_mem (hKInclusion_2 hz)]
        exact hM z hz)
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hKInclusion_2 hz)]

private lemma integrableEqCircleAverage_2 {ρ G : Space n → ℝ} {M : ℝ} (hρ : ContDiffTsupportCondition ρ)
    (hG : Measurable G) (hM : ∀ z, |G z| ≤ M) {p : ℂ → Space n → Space n}
    (hp : Continuous (Function.uncurry p)) :
    Integrable (fun ζ => ρ ζ * Real.circleAverage (fun c => G (p c ζ)) 0 1) ∧
      Real.circleAverage (fun c => ∫ ζ, ρ ζ * G (p c ζ)) 0 1 =
        ∫ ζ, ρ ζ * Real.circleAverage (fun c => G (p c ζ)) 0 1 := by
  set μ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  set F : ℝ → Space n → ℝ := fun θ ζ => ρ ζ * G (p (circleMap 0 1 θ) ζ) with spaceCircleMap
  have hmeas : Measurable (Function.uncurry F) := by
    have h1 : Continuous fun q : ℝ × Space n => p (circleMap 0 1 q.1) q.2 :=
      hp.comp (((continuous_circleMap 0 1).comp continuous_fst).prodMk continuous_snd)
    exact (hρ.1.continuous.measurable.comp measurable_snd).mul (hG.comp h1.measurable)
  have hF : Integrable (Function.uncurry F) (μ.prod volume) := by
    refine Integrable.mono' ((integrable_const M).mul_prod hρ.integrableInProof)
      hmeas.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    simp only [Function.uncurry, spaceCircleMap, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ.2.1 q.2)]
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM _) (hρ.2.1 _)
  have encardEuclideanGeometry : ∀ f : ℂ → ℝ,
      Real.circleAverage f 0 1 = (2 * Real.pi)⁻¹ * ∫ θ, f (circleMap 0 1 θ) ∂μ := by
    intro f
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul]
  have hinner : ∀ ζ, ρ ζ * Real.circleAverage (fun c => G (p c ζ)) 0 1 =
      (2 * Real.pi)⁻¹ * ∫ θ, F θ ζ ∂μ := by
    intro ζ
    simp only [spaceCircleMap]
    rw [encardEuclideanGeometry, integral_const_mul]
    ring
  refine ⟨?_, ?_⟩
  · simp_rw [hinner]
    exact hF.integral_prod_right.const_mul _
  · rw [encardEuclideanGeometry]
    simp_rw [hinner]
    rw [integral_const_mul, integral_integral_swap hF]

private lemma integralIdentity_48 {ρ : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) (f : Space n → ℝ)
    {c : ℂ} (hc : ‖c‖ = 1) : ∫ ζ, ρ ζ * f (c • ζ) = ∫ ζ, ρ ζ * f ζ := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have matrixZMod_46 : MeasurePreserving (fun z : ℂ => c * z) := by
    let u : Circle := ⟨c, mem_sphere_zero_iff_norm.2 hc⟩
    convert (rotation u).measurePreserving using 1
    exact funext fun z => by rw [rotation_apply]
  have hT : MeasurePreserving (fun ζ : Space n => c • ζ) := volume_preserving_pi fun _ => matrixZMod_46
  have hE : MeasurableEmbedding (fun ζ : Space n => c • ζ) :=
    (Homeomorph.smulOfNeZero c hc0).measurableEmbedding
  calc ∫ ζ, ρ ζ * f (c • ζ) = ∫ ζ, (fun ξ => ρ ξ * f ξ) (c • ζ) := by
        congr 1
        ext ζ
        simp only [hρ.2.2.2.2 c ζ hc]
    _ = ∫ ζ, ρ ζ * f ζ := hT.integral_comp hE (fun ξ => ρ ξ * f ξ)

private lemma contDiffGtIntegral_3 {ρ G : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) (hG : Integrable G)
    {s : ℝ} (hs : 0 < s) : ContDiff ℝ ∞ (fun x => ∫ ζ, ρ ζ * G (x + s • ζ)) := by
  set φ : Space n → ℝ := fun t => ρ ((-s⁻¹) • t) with spaceInProof_40
  have hφ : ContDiff ℝ ∞ φ := hρ.1.comp (contDiff_const_smul _)
  have hφc : HasCompactSupport φ := hρ.hasCompactSupportInProof.comp_smul (by simp [hs.ne'])
  have key : (fun x => ∫ ζ, ρ ζ * G (x + s • ζ)) = fun x =>
      |((-s) ^ Module.finrank ℝ (Space n))⁻¹| • convolution φ G (ContinuousLinearMap.lsmul ℝ ℝ) volume x := by
    ext x
    have h := Measure.integral_comp_smul (volume : Measure (Space n)) (fun t => φ t * G (x - t)) (-s)
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [smul_eq_mul] at h
    rw [← h]
    congr 1
    ext ζ
    have h1 : (-s⁻¹) • ((-s) • ζ) = ζ := by
      rw [smul_smul, neg_mul_neg, inv_mul_cancel₀ hs.ne', one_smul]
    have h2 : x - (-s) • ζ = x + s • ζ := by rw [neg_smul, sub_neg_eq_add]
    rw [spaceInProof_40]
    dsimp only
    rw [h1, h2]
  rw [key]
  exact (hφc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ hG.locallyIntegrable).const_smul _

private lemma integralIdentity_50 {ρ G w : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) {s : ℝ} (hs : 0 < s)
    {x : Space n} (h : ∀ z ∈ ball x s, G z = w z) :
    arithmeticHyperbolic ρ s w x = ∫ ζ, ρ ζ * G (x + s • ζ) := by
  unfold arithmeticHyperbolic
  congr 1
  ext ζ
  by_cases hζ : ρ ζ = 0
  · simp [hζ]
  · rw [h]
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_lt_of_lt_one_right hs (hρ.placeLtOne hζ)

private lemma integrableGtMul_6 {ρ G : Space n → ℝ} {M : ℝ} (hρ : ContDiffTsupportCondition ρ) (hG : Measurable G)
    (hM : ∀ z, |G z| ≤ M) {q : Space n → Space n} (hq : Continuous q) :
    Integrable (fun ζ => ρ ζ * G (q ζ)) := by
  refine Integrable.mono' (hρ.integrableInProof.mul_const M)
    (hρ.1.continuous.measurable.mul (hG.comp hq.measurable)).aestronglyMeasurable
    (Eventually.of_forall fun ζ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ.2.1 ζ)]
  exact mul_le_mul_of_nonneg_left (hM _) (hρ.2.1 _)

private lemma unfoldFderivEq {f g : Space n → ℝ} {y : Space n} (h : f =ᶠ[𝓝 y] g) (v : Space n) :
    fderivInProof f y v = fderivInProof g y v := by
  have h' : fderiv ℝ f =ᶠ[𝓝 y] fderiv ℝ g := h.eventuallyEq_nhds.mono fun z hz => hz.fderiv_eq
  have : fderiv ℝ (fderiv ℝ f) y = fderiv ℝ (fderiv ℝ g) y := h'.fderiv_eq
  simp only [fderivInProof, this]

private lemma isCompactClosedBallIntegralLe {Ω : Set (Space n)} {w ρ : Space n → ℝ} (mvPowerSeriesPderiv : IsOpen Ω)
    (hw : ExpConditionClosedBallCondition Ω w) (hρ : ContDiffTsupportCondition ρ) {s : ℝ} (hs : 0 < s) {y : Space n}
    (hy : closedBall y s ⊆ Ω) : w y ≤ arithmeticHyperbolic ρ s w y := by
  obtain ⟨G, monicInProof_33, -, ⟨M, hM⟩, submoduleInProof_679⟩ := hw.1.measurableLeEqOn mvPowerSeriesPderiv (isCompact_closedBall y s) hy
  rw [integralIdentity_50 hρ hs fun z hz => submoduleInProof_679 (ball_subset_closedBall hz)]
  obtain ⟨hint, heq⟩ := integrableEqCircleAverage_2 (p := fun c ζ => y + c • (s • ζ)) hρ monicInProof_33 hM
    (by rw [Function.uncurry_def]; fun_prop)
  have matrixZMod_46 : Real.circleAverage (fun c => ∫ ζ, ρ ζ * G (y + c • (s • ζ))) 0 1 =
      ∫ ζ, ρ ζ * G (y + s • ζ) := by
    refine Real.circleAverage_const_on_circle fun c hc => ?_
    rw [abs_one, mem_sphere_zero_iff_norm] at hc
    rw [show (fun ζ => ρ ζ * G (y + c • (s • ζ))) = fun ζ => ρ ζ * G (y + s • (c • ζ)) from
      funext fun ζ => by rw [smul_comm]]
    exact integralIdentity_48 hρ (fun ζ => G (y + s • ζ)) hc
  rw [← matrixZMod_46, heq]
  have finsuppSingle_53 : ∀ ζ, ρ ζ ≠ 0 → ∀ c : ℂ, ‖c‖ ≤ 1 → y + c • (s • ζ) ∈ closedBall y s :=
    fun ζ hζ c hc => by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, norm_smul,
        Real.norm_of_nonneg hs.le]
      have h1 := (hρ.placeLtOne hζ).le
      calc ‖c‖ * (s * ‖ζ‖) ≤ 1 * (s * 1) := by gcongr
        _ = s := by ring
  calc w y = ∫ ζ, ρ ζ * w y := by rw [integral_mul_const, hρ.2.2.2.1, one_mul]
    _ ≤ _ := integral_mono (hρ.integrableInProof.mul_const _) hint fun ζ => ?_
  by_cases hζ : ρ ζ = 0
  · simp [hζ]
  refine mul_le_mul_of_nonneg_left ?_ (hρ.2.1 ζ)
  rw [Real.circleAverage_congr_sphere (f₂ := fun c => w (y + c • (s • ζ))) fun c hc => by
    rw [abs_one, mem_sphere_zero_iff_norm] at hc
    exact submoduleInProof_679 (finsuppSingle_53 ζ hζ c hc.le)]
  exact hw.2 y (s • ζ) fun c hc => hy (finsuppSingle_53 ζ hζ c (mem_closedBall_zero_iff.1 hc))

theorem existsSpaceHball : ArithmeticHyperbolicCondition_39 := by
  intro circleAverageInProof n
  refine ⟨existsSpace_3 n, fun Ω w ρ mvPowerSeriesPderiv hw hρ => ⟨fun y hy => ?_, fun s hs y hy => ?_⟩⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 mvPowerSeriesPderiv y hy
    have hK : closedBall y (ε / 2) ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hball
    obtain ⟨G, monicInProof_33, -, ⟨M, hM⟩, submoduleInProof_679⟩ := hw.1.measurableLeEqOn mvPowerSeriesPderiv (isCompact_closedBall y _) hK
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with s hs
      exact ha.trans_le
        (isCompactClosedBallIntegralLe mvPowerSeriesPderiv hw hρ hs.1 ((closedBall_subset_closedBall hs.2.le).trans hK))
    · have hu : ∀ᶠ z in 𝓝 y, w z < (w y + a) / 2 := by
        have := hw.1.1 y hy ((w y + a) / 2) (by linarith)
        rwa [mvPowerSeriesPderiv.nhdsWithin_eq hy] at this
      obtain ⟨η, hη, hByIdentity_6⟩ := Metric.eventually_nhds_iff_ball.1 hu
      filter_upwards [Ioo_mem_nhdsGT (lt_min hη (half_pos hε))] with s hs
      have hs0 : 0 < s := hs.1
      have hsub : ∀ z ∈ ball y s, z ∈ closedBall y (ε / 2) ∧ z ∈ ball y η := fun z hz =>
        ⟨ball_subset_closedBall (ball_subset_ball (hs.2.le.trans (min_le_right _ _)) hz),
          ball_subset_ball (hs.2.le.trans (min_le_left _ _)) hz⟩
      rw [integralIdentity_50 hρ hs0 fun z hz => submoduleInProof_679 (hsub z hz).1]
      calc ∫ ζ, ρ ζ * G (y + s • ζ) ≤ ∫ ζ, ρ ζ * ((w y + a) / 2) :=
            integral_mono (integrableGtMul_6 hρ monicInProof_33 hM (by fun_prop))
              (hρ.integrableInProof.mul_const _) fun ζ => ?_
        _ = (w y + a) / 2 := by rw [integral_mul_const, hρ.2.2.2.1, one_mul]
        _ < a := by linarith
      by_cases hζ : ρ ζ = 0
      · simp [hζ]
      refine mul_le_mul_of_nonneg_left ?_ (hρ.2.1 ζ)
      have hmem : y + s • ζ ∈ ball y s := by
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0.le]
        exact mul_lt_of_lt_one_right hs0 (hρ.placeLtOne hζ)
      rw [submoduleInProof_679 (hsub _ hmem).1]
      exact (hByIdentity_6 _ (hsub _ hmem).2).le
  · obtain ⟨δ, hδ, hAlgebraMapIdentity_49⟩ := (isCompact_closedBall y s).exists_cthickening_subset_open mvPowerSeriesPderiv hy
    rw [cthickening_closedBall hδ.le hs.le y] at hAlgebraMapIdentity_49
    obtain ⟨G, monicInProof_33, hLe_48, ⟨M, hM⟩, submoduleInProof_679⟩ :=
      hw.1.measurableLeEqOn mvPowerSeriesPderiv (isCompact_closedBall y _) hAlgebraMapIdentity_49
    set u : Space n → ℝ := fun x => ∫ ζ, ρ ζ * G (x + s • ζ) with starProjectionInProof
    have hu : ContDiff ℝ ∞ u := contDiffGtIntegral_3 hρ hLe_48 hs
    have valuationAlgebraMap_5 : ∀ x ∈ ball y δ, arithmeticHyperbolic ρ s w x = u x := fun x hx =>
      integralIdentity_50 hρ hs fun z hz => submoduleInProof_679 (by
        rw [mem_closedBall]
        rw [mem_ball] at hx hz
        linarith [dist_triangle z x y])
    have logHeightLeFinrank : arithmeticHyperbolic ρ s w =ᶠ[𝓝 y] u := Filter.eventually_of_mem (ball_mem_nhds y hδ) valuationAlgebraMap_5
    refine ⟨hu.contDiffAt.congr_of_eventuallyEq logHeightLeFinrank, isCompactClosedBallIntegralLe mvPowerSeriesPderiv hw hρ hs hy, fun v => ?_⟩
    rw [unfoldFderivEq logHeightLeFinrank]
    have cexpInProof_23 : ExpConditionClosedBallCondition (ball y (δ / 2)) u := by
      refine ⟨⟨hu.continuous.upperSemicontinuous.upperSemicontinuousOn _, fun x _ =>
        ⟨u x - 1, ((hu.continuous.tendsto x).eventually (Ioi_mem_nhds (by linarith))).mono
          fun z hz => le_of_lt hz⟩⟩, ?_⟩
      intro x v hvImpl
      obtain ⟨hint, heq⟩ := integrableEqCircleAverage_2 (p := fun c ζ => x + c • v + s • ζ) hρ monicInProof_33
        hM (by rw [Function.uncurry_def]; fun_prop)
      simp only [starProjectionInProof]
      rw [heq]
      refine integral_mono (integrableGtMul_6 hρ monicInProof_33 hM (by fun_prop)) hint fun ζ => ?_
      by_cases hζ : ρ ζ = 0
      · simp [hζ]
      refine mul_le_mul_of_nonneg_left ?_ (hρ.2.1 ζ)
      have hmem : ∀ c ∈ closedBall (0 : ℂ) 1, x + c • v + s • ζ ∈ closedBall y (δ + s) :=
        fun c hc => by
          have h1 := hvImpl c hc
          rw [mem_ball] at h1
          rw [mem_closedBall]
          have h2 : ‖s • ζ‖ < s := by
            rw [norm_smul, Real.norm_of_nonneg hs.le]
            exact mul_lt_of_lt_one_right hs (hρ.placeLtOne hζ)
          calc dist (x + c • v + s • ζ) y ≤ dist (x + c • v) y + ‖s • ζ‖ := by
                rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm]
                exact norm_add_le _ _
            _ ≤ δ + s := by linarith
      have h0 := hmem 0 (by simp)
      simp only [zero_smul, add_zero] at h0
      rw [submoduleInProof_679 h0, Real.circleAverage_congr_sphere (f₂ := fun c => w (x + s • ζ + c • v))
        fun c hc => by
          rw [abs_one] at hc
          simp only
          rw [add_right_comm x (s • ζ)]
          exact submoduleInProof_679 (hmem c (sphere_subset_closedBall hc))]
      exact hw.2 (x + s • ζ) v fun c hc => hAlgebraMapIdentity_49 (by rw [add_right_comm]; exact hmem c hc)
    have hBallIdentity_12 := (circleAverageInProof n (ball y (δ / 2)) u isOpen_ball cexpInProof_23.1).2 cexpInProof_23
    exact hBallIdentity_12 y (mem_ball_self (half_pos hδ)) u hu (by rw [sub_self]; exact isLocalMax_const) v

end Arithmetic.Hyperbolic
