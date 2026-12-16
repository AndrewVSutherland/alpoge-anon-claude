import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open Metric Set Filter Topology Complex Real
open scoped ComplexConjugate

namespace Arithmetic.Hyperbolic

private lemma existsAnalyticOnNhdBall_2 {g : ℝ → ℂ} (hg : AnalyticAt ℝ g 0) :
    ∃ ρ > (0 : ℝ), ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 ρ) ∧ ∀ t : ℝ, |t| < ρ → G t = g t := by
  obtain ⟨p, r, hp⟩ := hg
  obtain ⟨ρ, kInProof, hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  set q : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (fun n => p.coeff n)
    with rangePolynomial_2
  have hnorm : ∀ n, ‖q n‖ = ‖p n‖ := fun n => by
    rw [rangePolynomial_2, FormalMultilinearSeries.ofScalars_norm, FormalMultilinearSeries.norm_apply_eq_norm_coef]
  have hradImpl : p.radius ≤ q.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun t ht => ?_
    obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius ht
    exact q.le_radius_of_bound C fun n => by rw [hnorm]; exact hC n
  have hBoundedDegreeIdentity_4 : (ρ : ENNReal) < q.radius := lt_of_lt_of_le hρr (hp.r_le.trans hradImpl)
  have hq := q.hasFPowerSeriesOnBall (lt_of_le_of_lt zero_le hBoundedDegreeIdentity_4)
  have hmemC : ∀ w : ℂ, w ∈ ball (0 : ℂ) ρ → w ∈ eball (0 : ℂ) (ρ : ENNReal) :=
    fun w hw => by rwa [Metric.eball_coe]
  have hFinrankEqMemRange : ∀ t : ℝ, t ∈ ball (0 : ℝ) ρ → t ∈ eball (0 : ℝ) (ρ : ENNReal) :=
    fun t ht => by rwa [Metric.eball_coe]
  refine ⟨ρ, by exact_mod_cast kInProof, q.sum, fun w hw => hq.analyticAt_of_mem ?_, fun t ht => ?_⟩
  · exact Metric.eball_subset_eball hBoundedDegreeIdentity_4.le (hmemC w hw)
  · have ht' : t ∈ eball (0 : ℝ) r :=
      Metric.eball_subset_eball hρr.le (hFinrankEqMemRange t (by rwa [mem_ball_zero_iff, Real.norm_eq_abs]))
    have hs := hp.hasSum ht'
    rw [zero_add] at hs
    refine HasSum.tsum_eq ?_
    convert hs using 1
    funext n
    rw [rangePolynomial_2, FormalMultilinearSeries.ofScalars_apply_eq, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      Complex.real_smul, smul_eq_mul]
    push_cast
    ring

private lemma existsAnalyticOnNhdBall_3 {f : ℂ → ℂ} (hf : AnalyticOnNhd ℝ f (sphere 0 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ sphere (0 : ℂ) 1) :
    ∃ s > (0 : ℝ), ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball z₀ s) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, z ∈ ball z₀ s → F z = f z := by
  have ltOrEqInProof : ‖z₀‖ = 1 := by simpa using hz₀
  have hZeroPowDistinct : z₀ ≠ 0 := by rintro rfl; simp at ltOrEqInProof
  have hparImpl : AnalyticAt ℝ (fun t : ℝ => z₀ * exp ((t : ℂ) * I)) 0 := by
    have h1 : AnalyticAt ℝ (fun t : ℝ => (t : ℂ)) 0 := Complex.ofRealCLM.analyticAt 0
    have h2 : AnalyticAt ℂ (fun w : ℂ => z₀ * exp (w * I)) ((0 : ℝ) : ℂ) :=
      analyticAt_const.mul ((analyticAt_id.mul analyticAt_const).cexp)
    exact h2.restrictScalars.comp h1
  have hg : AnalyticAt ℝ (fun t : ℝ => f (z₀ * exp ((t : ℂ) * I))) 0 := by
    have : AnalyticAt ℝ f (z₀ * exp (((0 : ℝ) : ℂ) * I)) := by simpa using hf z₀ hz₀
    exact AnalyticAt.comp (g := f) (f := fun t : ℝ => z₀ * exp ((t : ℂ) * I)) this hparImpl
  obtain ⟨ρ, hρ, G, hG, hFInProof⟩ := existsAnalyticOnNhdBall_2 hg
  have hcont : ContinuousAt (fun z => -I * log (z / z₀)) z₀ := by
    have : z₀ / z₀ ∈ slitPlane := by rw [div_self hZeroPowDistinct]; exact one_mem_slitPlane
    exact continuousAt_const.mul (ContinuousAt.comp (g := Complex.log) (f := fun z => z / z₀) (continuousAt_clog this)
      (continuousAt_id.div_const _))
  obtain ⟨s₁, hs₁, hSummableIdentity_3⟩ := Metric.continuousAt_iff.1 hcont ρ hρ
  have finsuppSingle_53 : ∀ z ∈ ball z₀ (min s₁ 1), z / z₀ ∈ slitPlane ∧ -I * log (z / z₀) ∈ ball 0 ρ := by
    intro z hz
    rw [mem_ball] at hz
    refine ⟨?_, ?_⟩
    · have h1 : ‖z / z₀ - 1‖ < 1 := by
        rw [div_sub_one hZeroPowDistinct, norm_div, ltOrEqInProof, div_one, ← dist_eq_norm]
        exact lt_of_lt_of_le hz (min_le_right _ _)
      have := mem_slitPlane_of_norm_lt_one (z := z / z₀ - 1) h1
      simpa using this
    · have := hSummableIdentity_3 (lt_of_lt_of_le hz (min_le_left _ _))
      rw [div_self hZeroPowDistinct, Complex.log_one, mul_zero] at this
      rwa [mem_ball]
  refine ⟨min s₁ 1, lt_min hs₁ one_pos, fun z => G (-I * log (z / z₀)), fun z hz => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := finsuppSingle_53 z hz
    have hl : AnalyticAt ℂ (fun z => Complex.log (z / z₀)) z :=
      AnalyticAt.comp (g := Complex.log) (f := fun z => z / z₀) (analyticAt_clog h1) analyticAt_id.div_const
    have hinImpl : AnalyticAt ℂ (fun z => -I * Complex.log (z / z₀)) z := analyticAt_const.mul hl
    exact AnalyticAt.comp (g := G) (f := fun z => -I * Complex.log (z / z₀)) (hG _ h2) hinImpl
  · intro z hz hzb
    obtain ⟨-, h2⟩ := finsuppSingle_53 z hzb
    have hznImpl : ‖z‖ = 1 := by simpa using hz
    have hwn : ‖z / z₀‖ = 1 := by rw [norm_div, hznImpl, ltOrEqInProof, div_one]
    have hargImpl : -I * log (z / z₀) = ((z / z₀).arg : ℂ) := by
      apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, hznImpl, ltOrEqInProof]
    rw [hargImpl, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at h2
    show G (-I * log (z / z₀)) = f z
    rw [hargImpl, hFInProof _ h2]
    have := Complex.norm_mul_exp_arg_mul_I (z / z₀)
    rw [hwn, Complex.ofReal_one, one_mul] at this
    rw [this, mul_div_cancel₀ _ hZeroPowDistinct]

private lemma wMemSphere {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ∃ᶠ w in 𝓝[≠] z, w ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm] at hz
  have hz0Impl : z ≠ 0 := by rintro rfl; simp at hz
  rw [Filter.frequently_iff]
  intro S hS
  obtain ⟨u, hu, hzu, hsub⟩ := mem_nhdsWithin.1 hS
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hu z hzu
  set t : ℝ := min (ε / 2) 1 with ht
  have ht0Impl : 0 < t := by positivity
  have ht1Impl : t ≤ 1 := min_le_right _ _
  have hLtOfLeOfLtIdentity : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨z * exp (t * I), hsub ⟨hball ?_, ?_⟩, ?_⟩
  · rw [mem_ball, dist_eq_norm]
    calc ‖z * exp (t * I) - z‖ = ‖exp (t * I) - 1‖ := by
          rw [← mul_sub_one, norm_mul, hz, one_mul]
      _ ≤ ‖t‖ := by
          have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)
          rwa [mul_comm] at this
      _ < ε := by rw [Real.norm_of_nonneg ht0Impl.le]; exact hLtOfLeOfLtIdentity
  · simp only [mem_compl_iff, mem_singleton_iff]
    intro h
    have h1 : exp (t * I) = 1 := mul_left_cancel₀ hz0Impl (h.trans (mul_one z).symm)
    have h2 := Complex.exp_ofReal_mul_I_im t
    rw [h1, Complex.one_im] at h2
    have h3 : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0Impl (by linarith [Real.pi_gt_three])
    linarith
  · rw [mem_sphere_zero_iff_norm, norm_mul, hz, one_mul, Complex.norm_exp_ofReal_mul_I]

private lemma analyticOnNhdIdentity_4 {f : ℂ → ℂ} {K : Set ℂ}
    (hK : ∀ z ∈ K, ∃ᶠ w in 𝓝[≠] z, w ∈ K)
    (hloc : ∀ z₀ ∈ K, ∃ s > (0 : ℝ), ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball z₀ s) ∧
      ∀ z ∈ K, z ∈ ball z₀ s → F z = f z) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F U ∧ ∀ z ∈ K, F z = f z := by
  classical
  choose! s hs F hF hFf using hloc
  have aux : ∀ z₁ ∈ K, ∀ z₂ ∈ K, s z₁ ≤ s z₂ → ∀ w, w ∈ ball z₁ (s z₁ / 4) →
      w ∈ ball z₂ (s z₂ / 4) → F z₁ w = F z₂ w := by
    intro z₁ h₁ z₂ h₂ hle w hw₁ hw₂
    have hs₁ := hs z₁ h₁
    have hsub1Impl : ball z₁ (s z₁ / 4) ⊆ ball z₁ (s z₁) := ball_subset_ball (by linarith)
    have hsub2 : ball z₁ (s z₁ / 4) ⊆ ball z₂ (s z₂) := by
      intro y hy
      rw [mem_ball] at hy hw₁ hw₂ ⊢
      calc dist y z₂ ≤ dist y z₁ + dist z₁ w + dist w z₂ := dist_triangle4 _ _ _ _
        _ < s z₂ := by rw [dist_comm z₁ w]; linarith
    have hc : z₁ ∈ ball z₁ (s z₁ / 4) := mem_ball_self (by linarith)
    have heq : EqOn (F z₁) (F z₂) (ball z₁ (s z₁ / 4)) := by
      apply AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq ((hF z₁ h₁).mono hsub1Impl)
        ((hF z₂ h₂).mono hsub2) (convex_ball _ _).isPreconnected hc
      have logHeightLeFinrank : ∀ᶠ y in 𝓝[≠] z₁, y ∈ ball z₁ (s z₁ / 4) :=
        eventually_nhdsWithin_of_eventually_nhds (isOpen_ball.mem_nhds hc)
      refine ((hK z₁ h₁).and_eventually logHeightLeFinrank).mono ?_
      rintro y ⟨hIsIntegralIdentity, hy⟩
      rw [hFf z₁ h₁ y hIsIntegralIdentity (hsub1Impl hy), hFf z₂ h₂ y hIsIntegralIdentity (hsub2 hy)]
    exact heq hw₁
  have key : ∀ z₁ ∈ K, ∀ z₂ ∈ K, ∀ w, w ∈ ball z₁ (s z₁ / 4) → w ∈ ball z₂ (s z₂ / 4) →
      F z₁ w = F z₂ w := by
    intro z₁ h₁ z₂ h₂ w hw₁ hw₂
    rcases le_total (s z₁) (s z₂) with h | h
    · exact aux z₁ h₁ z₂ h₂ h w hw₁ hw₂
    · exact (aux z₂ h₂ z₁ h₁ h w hw₂ hw₁).symm
  set U := ⋃ z₀ ∈ K, ball z₀ (s z₀ / 4) with hU
  have hcenterImpl : ∀ z ∈ U, ∃ z₀ ∈ K, z ∈ ball z₀ (s z₀ / 4) := by
    intro z hz
    simpa only [hU, mem_iUnion, exists_prop] using hz
  choose! c hcKImpl hcz using hcenterImpl
  have hKU : K ⊆ U := fun z hz => mem_biUnion hz (mem_ball_self (by linarith [hs z hz]))
  refine ⟨U, isOpen_biUnion fun z₀ _ => isOpen_ball, hKU, fun z => F (c z) z, ?_, ?_⟩
  · intro z hz
    have hMvPolynomialIdentity_41 := hcz z hz
    have hloc : F (c z) =ᶠ[𝓝 z] fun y => F (c y) y := by
      filter_upwards [isOpen_ball.mem_nhds hMvPolynomialIdentity_41] with y hy
      have hyU : y ∈ U := mem_biUnion (hcKImpl z hz) hy
      exact key _ (hcKImpl z hz) _ (hcKImpl y hyU) y hy (hcz y hyU)
    have hsubc : ball (c z) (s (c z) / 4) ⊆ ball (c z) (s (c z)) :=
      ball_subset_ball (by linarith [hs _ (hcKImpl z hz)])
    exact ((hF _ (hcKImpl z hz)) z (hsubc hMvPolynomialIdentity_41)).congr hloc
  · intro z hz
    have hzUImpl := hKU hz
    exact hFf _ (hcKImpl z hzUImpl) z hz (ball_subset_ball (by linarith [hs _ (hcKImpl z hzUImpl)]) (hcz z hzUImpl))

private lemma zMemU {U : Set ℂ} (hU : IsOpen U)
    (hsub : sphere (0 : ℂ) 1 ⊆ U) :
    ∃ r R : ℝ, 0 < r ∧ r < 1 ∧ 1 < R ∧ ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ R → z ∈ U := by
  obtain ⟨δ, hδ, hSupportMatrix⟩ := (isCompact_sphere (0 : ℂ) 1).exists_cthickening_subset_open hU hsub
  set ε := min δ (1 / 2) with hε
  have hε0 : 0 < ε := by positivity
  have hεδ : ε ≤ δ := min_le_left _ _
  have hε2 : ε ≤ 1 / 2 := min_le_right _ _
  refine ⟨1 - ε, 1 + ε, by linarith, by linarith, by linarith, fun z h1 h2 => hSupportMatrix ?_⟩
  have hn : 0 < ‖z‖ := by linarith
  apply Metric.mem_cthickening_of_dist_le z ((‖z‖⁻¹ : ℝ) • z) δ
  · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn,
      inv_mul_cancel₀ hn.ne']
  · have hd : dist z ((‖z‖⁻¹ : ℝ) • z) = |‖z‖ - 1| := by
      rw [dist_eq_norm, ← one_smul ℝ z, smul_smul, mul_one, ← sub_smul, one_smul, norm_smul,
        Real.norm_eq_abs]
      rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn]
      congr 1
      field_simp
    rw [hd, abs_le]
    constructor <;> linarith

private lemma powIdentity_735 (g : ℂ → ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    (∮ ζ in C(0, ρ), g ζ) = ∮ η in C(0, ρ⁻¹), (η⁻¹) ^ 2 • g η⁻¹ := by
  simp only [circleIntegral, deriv_circleMap]
  set h : ℝ → ℂ := fun θ => (circleMap 0 ρ θ * I) • g (circleMap 0 ρ θ) with hh
  have hper : Function.Periodic h (2 * π) := fun θ => by
    simp only [hh, periodic_circleMap 0 ρ θ]
  have hinv : ∀ θ : ℝ, circleMap 0 ρ⁻¹ θ = (circleMap 0 ρ (-θ))⁻¹ := by
    intro θ
    simp only [circleMap, zero_add, ofReal_inv, ofReal_neg, neg_mul, Complex.exp_neg, mul_inv, inv_inv]
  have hNeInProof : ∀ θ : ℝ, circleMap 0 ρ (-θ) ≠ 0 := fun θ => circleMap_ne_center hρ.ne'
  have key : ∀ θ : ℝ, (circleMap 0 ρ⁻¹ θ * I) • ((circleMap 0 ρ⁻¹ θ)⁻¹ ^ 2 • g (circleMap 0 ρ⁻¹ θ)⁻¹)
      = h (-θ) := by
    intro θ
    rw [hinv, inv_inv, hh]
    simp only [smul_eq_mul]
    field_simp [hNeInProof θ]
  simp_rw [key]
  rw [intervalIntegral.integral_comp_neg, neg_zero]
  have := hper.intervalIntegral_add_eq (-(2 * π)) 0
  rw [neg_add_cancel, zero_add] at this
  exact this.symm

private lemma mulEqSub_23 {F : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : AnalyticOnNhd ℂ F U) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hLamEqZero : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ R → z ∈ U) {z : ℂ} (hz₁ : r < ‖z‖) (hz₂ : ‖z‖ < R) :
    (2 * π * I : ℂ) • F z =
      (∮ ζ in C(0, R), (ζ - z)⁻¹ • F ζ) - ∮ ζ in C(0, r), (ζ - z)⁻¹ • F ζ := by
  have hR0Impl : 0 < R := hr.trans hrR
  have hzUImpl : z ∈ U := hLamEqZero z hz₁.le hz₂.le
  have hDLeCard : DifferentiableOn ℂ (dslope F z) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds hzUImpl)).2 hF.differentiableOn
  have differentiableAtInProof_33 : DifferentiableOn ℂ (fun ζ => ζ • dslope F z ζ) U := differentiableOn_id.smul hDLeCard
  have hsub : closedBall (0 : ℂ) R \ ball 0 r ⊆ U := fun w hw => by
    rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hw
    exact hLamEqZero w hw.2 hw.1
  have hCauchySeqEqBy := Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    hr hrR.le (f := fun ζ => ζ • dslope F z ζ) Set.countable_empty (differentiableAtInProof_33.continuousOn.mono hsub)
    (fun w hw => differentiableAtInProof_33.differentiableAt (hU.mem_nhds (hsub ⟨ball_subset_closedBall hw.1.1,
      fun h => hw.1.2 (ball_subset_closedBall h)⟩)))
  have hDslopeIdentity : ∀ ρ > (0 : ℝ), (∮ ζ in C(0, ρ), (ζ - 0)⁻¹ • (ζ • dslope F z ζ)) =
      ∮ ζ in C(0, ρ), dslope F z ζ := by
    intro ρ hρ
    apply circleIntegral.integral_congr hρ.le
    intro ζ hζ
    have hValueNonneg_2 : ζ ≠ 0 := ne_of_mem_sphere hζ hρ.ne'
    simp only [sub_zero, smul_eq_mul]
    field_simp
  rw [hDslopeIdentity R hR0Impl, hDslopeIdentity r hr] at hCauchySeqEqBy
  have hds : ∀ ρ > (0 : ℝ), ρ ≠ ‖z‖ → sphere (0 : ℂ) ρ ⊆ U → (∮ ζ in C(0, ρ), dslope F z ζ) =
      (∮ ζ in C(0, ρ), (ζ - z)⁻¹ • F ζ) - (∮ ζ in C(0, ρ), (ζ - z)⁻¹) • F z := by
    intro ρ hρ hNormIdentity_2 circleIntegralInProof
    have hNeInProof : ∀ ζ ∈ sphere (0 : ℂ) ρ, ζ ≠ z := fun ζ hζ h => hNormIdentity_2 (by
      rw [← h]; exact (mem_sphere_zero_iff_norm.1 hζ).symm)
    have hinv : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (sphere 0 ρ) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ => sub_ne_zero.2 (hNeInProof ζ hζ)
    have h1 : CircleIntegrable (fun ζ => (ζ - z)⁻¹ • F ζ) 0 ρ :=
      (hinv.smul (hF.continuousOn.mono circleIntegralInProof)).circleIntegrable hρ.le
    have h2 : CircleIntegrable (fun ζ => (ζ - z)⁻¹ • F z) 0 ρ :=
      (hinv.smul continuousOn_const).circleIntegrable hρ.le
    rw [← circleIntegral.integral_smul_const, ← circleIntegral.integral_sub h1 h2]
    apply circleIntegral.integral_congr hρ.le
    intro ζ hζ
    simp only [dslope_of_ne _ (hNeInProof ζ hζ), slope_def_module, smul_sub]
  have hMetricIdentity_6 : ∀ ρ, r ≤ ρ → ρ ≤ R → sphere (0 : ℂ) ρ ⊆ U := fun ρ h1 h2 w hw => by
    rw [mem_sphere_zero_iff_norm] at hw
    exact hLamEqZero w (hw ▸ h1) (hw ▸ h2)
  rw [hds R hR0Impl hz₂.ne' (hMetricIdentity_6 R hrR.le le_rfl), hds r hr hz₁.ne (hMetricIdentity_6 r le_rfl hrR.le),
    circleIntegral.integral_sub_inv_of_mem_ball (by rwa [mem_ball_zero_iff])] at hCauchySeqEqBy
  have hzeroImpl : (∮ ζ in C(0, r), (ζ - z)⁻¹) = 0 := by
    have hnz : ∀ ζ ∈ closedBall (0 : ℂ) r, ζ - z ≠ 0 := fun ζ hζ h => by
      rw [sub_eq_zero] at h
      rw [h, mem_closedBall_zero_iff] at hζ
      linarith
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le Set.countable_empty
      ((continuousOn_id.sub continuousOn_const).inv₀ hnz)
      (fun ζ hζ => (differentiableAt_id.sub_const z).inv (hnz ζ (ball_subset_closedBall hζ.1)))
  rw [hzeroImpl, zero_smul, sub_zero] at hCauchySeqEqBy
  rw [← hCauchySeqEqBy]
  abel

theorem sphereContinuousOn : AnalyticOnNhdSphereCondition_2 := by
  intro f hf
  obtain ⟨U, hUo, hKU, F, hFUImpl, hFf⟩ := analyticOnNhdIdentity_4 (K := sphere (0 : ℂ) 1)
    (f := f) (fun z hz => wMemSphere hz) (fun z₀ hz₀ => existsAnalyticOnNhdBall_3 hf hz₀)
  obtain ⟨r, R, hr0, hr1, hR1, hLamEqZero⟩ := zMemU hUo hKU
  have hFc : ContinuousOn F U := hFUImpl.continuousOn
  have hCastSuccIdentity_2 : CircleIntegrable F 0 R := by
    refine ContinuousOn.circleIntegrable (by linarith) (hFc.mono fun z hz => hLamEqZero z ?_ ?_) <;>
      · rw [mem_sphere_zero_iff_norm] at hz; linarith
  have hContinuousOnEqBy : ContinuousOn (fun η => F η⁻¹) (sphere 0 r⁻¹) := by
    intro η hη
    rw [mem_sphere_zero_iff_norm] at hη
    have hValueNonneg_21 : η ≠ 0 := norm_ne_zero_iff.1 (by rw [hη]; positivity)
    have hmem : η⁻¹ ∈ U := hLamEqZero _ (by rw [norm_inv, hη, inv_inv]) (by rw [norm_inv, hη, inv_inv]; linarith)
    exact ((hFc.continuousAt (hUo.mem_nhds hmem)).comp (continuousAt_inv₀ hValueNonneg_21)).continuousWithinAt
  have hri : CircleIntegrable (fun η => F η⁻¹) 0 r⁻¹ := hContinuousOnEqBy.circleIntegrable (by positivity)
  have hint : ∀ w : ℂ, ‖w‖ ≠ r⁻¹ → CircleIntegrable (fun η => (η - w)⁻¹ • F η⁻¹) 0 r⁻¹ := by
    intro w hw
    have h1 : ContinuousOn (fun η : ℂ => (η - w)⁻¹) (sphere 0 r⁻¹) := by
      refine (continuousOn_id.sub continuousOn_const).inv₀ fun η hη => sub_ne_zero.2 ?_
      rintro rfl
      rw [mem_sphere_zero_iff_norm] at hη
      exact hw hη
    exact ContinuousOn.circleIntegrable (by positivity) (h1.smul hContinuousOnEqBy)
  have hA := hasFPowerSeriesOn_cauchy_integral (R := (⟨R, by linarith⟩ : NNReal)) hCastSuccIdentity_2 (by exact_mod_cast (by linarith : (0:ℝ) < R))
  have hC := hasFPowerSeriesOn_cauchy_integral (R := (⟨r⁻¹, by positivity⟩ : NNReal)) hri (by exact_mod_cast (by positivity : (0:ℝ) < r⁻¹))
  set a : ℂ → ℂ := fun w => (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, R), (ζ - w)⁻¹ • F ζ with ha
  set c : ℂ → ℂ := fun w => (2 * π * I : ℂ)⁻¹ • ∮ η in C(0, r⁻¹), (η - w)⁻¹ • F η⁻¹ with hc
  have hmem : ∀ (ρ : NNReal) (w : ℂ), w ∈ ball (0 : ℂ) (ρ : ℝ) → w ∈ eball (0 : ℂ) (ρ : ENNReal) :=
    fun ρ w hw => by rwa [Metric.eball_coe]
  have arithmeticSubmoduleMatrix_87 : ∀ w ∈ ball (0 : ℂ) r⁻¹, AnalyticAt ℂ c w := fun w hw =>
    hC.analyticAt_of_mem (hmem ⟨r⁻¹, by positivity⟩ w hw)
  refine ⟨a, fun w => conj (c (conj w) - c 0), ?_, ?_, ?_⟩
  · intro z hz
    apply hA.analyticAt_of_mem
    apply hmem ⟨R, by linarith⟩ z
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff]
    show ‖z‖ < R
    linarith
  · have hd : DifferentiableOn ℂ (fun w => conj (c (conj w) - c 0)) (ball 0 r⁻¹) := by
      intro w hw
      have hw' : conj w ∈ ball (0 : ℂ) r⁻¹ := by
        rw [mem_ball_zero_iff] at hw ⊢; rwa [Complex.norm_conj]
      have h1 : DifferentiableAt ℂ (fun u => c u - c 0) (conj w) :=
        (arithmeticSubmoduleMatrix_87 _ hw').differentiableAt.sub_const _
      have h2 := h1.conj_conj
      rw [Complex.conj_conj] at h2
      exact h2.differentiableWithinAt
    intro z hz
    apply hd.analyticAt (isOpen_ball.mem_nhds _)
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt hz (one_lt_inv₀ hr0 |>.2 hr1)
  · intro z hz
    have hz1Impl : ‖z‖ = 1 := by rwa [mem_sphere_zero_iff_norm] at hz
    have hz0Impl : z ≠ 0 := by rintro rfl; simp at hz1Impl
    have hcz : conj z = z⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz1Impl]; simp
    have hFinrankIdentity_2 : 1 < r⁻¹ := (one_lt_inv₀ hr0).2 hr1
    have hmainImpl := mulEqSub_23 hUo hFUImpl hr0 (by linarith) hLamEqZero
      (z := z) (by linarith) (by linarith)
    rw [powIdentity_735 _ hr0] at hmainImpl
    have hsplit : (∮ η in C(0, r⁻¹), (η⁻¹) ^ 2 • ((η⁻¹ - z)⁻¹ • F η⁻¹)) =
        (∮ η in C(0, r⁻¹), (η - 0)⁻¹ • F η⁻¹) - ∮ η in C(0, r⁻¹), (η - conj z)⁻¹ • F η⁻¹ := by
      rw [← circleIntegral.integral_sub (hint 0 (by rw [norm_zero]; positivity))
        (hint (conj z) (by rw [Complex.norm_conj, hz1Impl]; exact hFinrankIdentity_2.ne))]
      apply circleIntegral.integral_congr (by positivity)
      intro η hη
      rw [mem_sphere_zero_iff_norm] at hη
      have hValueNonneg_21 : η ≠ 0 := norm_ne_zero_iff.1 (by rw [hη]; positivity)
      have hPowEqDivMulCancel : η - z⁻¹ ≠ 0 := by
        rw [sub_ne_zero]; rintro rfl
        rw [norm_inv, hz1Impl, inv_one] at hη
        exact hFinrankIdentity_2.ne hη
      have hSubDistinct_7 : η⁻¹ - z ≠ 0 := by
        intro h; apply hPowEqDivMulCancel; rw [sub_eq_zero] at h ⊢; rw [← h, inv_inv]
      have h3 : 1 - η * z ≠ 0 := by
        rw [show 1 - η * z = -z * (η - z⁻¹) by field_simp; ring]
        exact mul_ne_zero (neg_ne_zero.2 hz0Impl) hPowEqDivMulCancel
      have key : (η⁻¹) ^ 2 * (η⁻¹ - z)⁻¹ = η⁻¹ - (η - z⁻¹)⁻¹ := by
        have e1 : η⁻¹ - z = (1 - η * z) / η := by field_simp
        have e2 : η - z⁻¹ = -(1 - η * z) / z := by field_simp; ring
        rw [e1, e2, inv_div, inv_div]
        field_simp
        ring
      simp only [smul_eq_mul, sub_zero, hcz]
      rw [← mul_assoc, key, sub_mul]
    rw [hsplit] at hmainImpl
    rw [← hFf z hz]
    show F z = a z + conj (conj (c (conj z) - c 0))
    rw [Complex.conj_conj]
    have h2 : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
    calc F z = (2 * π * I : ℂ)⁻¹ • ((2 * π * I : ℂ) • F z) := by
          rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
      _ = a z + (c (conj z) - c 0) := by
          rw [hmainImpl]; simp only [ha, hc, smul_eq_mul]; ring

end Arithmetic.Hyperbolic
