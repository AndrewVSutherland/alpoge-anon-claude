import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.TendstoNhdsWithinNhdsMeasurableOfTheory

variable {n : ℕ} {ρ : Space n → ℝ}

private lemma normLtOne_35 (hρ : ContDiffTsupportCondition ρ) {ζ : Space n} (h : ρ ζ ≠ 0) : ‖ζ‖ < 1 := by
  have := hρ.2.2.1 (subset_tsupport ρ (Function.mem_support.mpr h))
  simpa [mem_ball_zero_iff] using this

private lemma addMemBall {y ζ : Space n} {s : ℝ} (hs : 0 < s) (hζ : ‖ζ‖ < 1) :
    y + s • ζ ∈ ball y s := by
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  nlinarith [norm_nonneg ζ]

private lemma hasCompactSupportInProof_3 (hρ : ContDiffTsupportCondition ρ) : HasCompactSupport ρ :=
  isCompact_of_isClosed_isBounded (isClosed_tsupport ρ) (isBounded_ball.subset hρ.2.2.1)

private lemma integrableInProof_14 (hρ : ContDiffTsupportCondition ρ) : Integrable ρ :=
  hρ.1.continuous.integrable_of_hasCompactSupport (hasCompactSupportInProof_3 hρ)

private lemma measurableIndicator_2 {Ω : Set (Space n)} {w : Space n → ℝ}
    (mvPowerSeriesPderiv : IsOpen Ω) (hw : UpperSemicontinuousOn w Ω) : Measurable (Ω.indicator w) := by
  refine measurable_of_Iio fun c => ?_
  have hopen : IsOpen (Ω ∩ w ⁻¹' Iio c) := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have h := hw x hx.1 c hx.2
    rw [nhdsWithin_eq_nhds.mpr (mvPowerSeriesPderiv.mem_nhds hx.1)] at h
    exact Filter.inter_mem (mvPowerSeriesPderiv.mem_nhds hx.1) h
  have he : Ω.indicator w ⁻¹' Iio c = (Ω ∩ w ⁻¹' Iio c) ∪ (Ωᶜ ∩ (fun _ => (0 : ℝ)) ⁻¹' Iio c) := by
    ext x
    by_cases hx : x ∈ Ω <;> simp [hx, Set.indicator]
  rw [he]
  exact hopen.measurableSet.union (mvPowerSeriesPderiv.measurableSet.compl.inter (measurable_const measurableSet_Iio))


theorem bBound_13 {n : ℕ} {ρ : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) {w : Space n → ℝ} {b : ℝ} {y : Space n}
    {s : ℝ} (hs : 0 < s) (hb : ∀ x ∈ ball y s, |w x| ≤ b) : |arithmeticHyperbolic ρ s w y| ≤ b := by
  have h1 : ‖arithmeticHyperbolic ρ s w y‖ ≤ ∫ ζ, ρ ζ * b := by
    refine norm_integral_le_of_norm_le ((integrableInProof_14 hρ).mul_const b) (Eventually.of_forall ?_)
    intro ζ
    by_cases h : ρ ζ = 0
    · simp [h]
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hρ.2.1 ζ), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hb _ (addMemBall hs (normLtOne_35 hρ h))) (hρ.2.1 ζ)
  rw [integral_mul_const, hρ.2.2.2.1, one_mul] at h1
  simpa [Real.norm_eq_abs] using h1

theorem hmeasMeasurableEq {n : ℕ} {ρ : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) {Ω : Set (Space n)} {w : Space n → ℝ}
    {b : ℝ} (mvPowerSeriesPderiv : IsOpen Ω) (hw : UpperSemicontinuousOn w Ω) (hb : ∀ y ∈ Ω, |w y| ≤ b) {y : Space n}
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (hy : closedBall y (s + ε) ⊆ Ω) :
    arithmeticHyperbolic ρ s (arithmeticHyperbolic ρ ε w) y = arithmeticHyperbolic ρ ε (arithmeticHyperbolic ρ s w) y := by
  have hmeas : Measurable (Ω.indicator w) := measurableIndicator_2 mvPowerSeriesPderiv hw
  have hmem : ∀ ζ ζ' : Space n, ρ ζ ≠ 0 → ρ ζ' ≠ 0 → y + s • ζ + ε • ζ' ∈ Ω := by
    intro ζ ζ' h h'
    apply hy
    rw [mem_closedBall, dist_eq_norm]
    have e : y + s • ζ + ε • ζ' - y = s • ζ + ε • ζ' := by abel
    rw [e]
    calc ‖s • ζ + ε • ζ'‖ ≤ ‖s • ζ‖ + ‖ε • ζ'‖ := norm_add_le _ _
      _ ≤ s + ε := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos hε]
        nlinarith [normLtOne_35 hρ h, normLtOne_35 hρ h', norm_nonneg ζ, norm_nonneg ζ']
  let G : Space n → Space n → ℝ := fun ζ ζ' => ρ ζ * (ρ ζ' * w (y + s • ζ + ε • ζ'))
  have hG : ∀ ζ ζ', G ζ ζ' = ρ ζ * (ρ ζ' * Ω.indicator w (y + s • ζ + ε • ζ')) := by
    intro ζ ζ'
    by_cases h : ρ ζ = 0
    · simp [G, h]
    by_cases h' : ρ ζ' = 0
    · simp [G, h']
    simp [G, Set.indicator_of_mem (hmem ζ ζ' h h')]
  have hint : Integrable (Function.uncurry G) (volume.prod volume) := by
    have integrableInProof_22 := integrableInProof_14 hρ
    have hc : Measurable ρ := hρ.1.continuous.measurable
    refine Integrable.mono' ((integrableInProof_22.mul_prod integrableInProof_22).mul_const b) ?_ (Eventually.of_forall ?_)
    · have he : Function.uncurry G = fun p : Space n × Space n => ρ p.1 * (ρ p.2 * Ω.indicator w (y + s • p.1 + ε • p.2)) := by
        funext p
        exact hG p.1 p.2
      rw [he]
      have hcomp : Measurable (fun p : Space n × Space n => y + s • p.1 + ε • p.2) :=
        (by fun_prop : Continuous (fun p : Space n × Space n => y + s • p.1 + ε • p.2)).measurable
      exact ((hc.comp measurable_fst).mul ((hc.comp measurable_snd).mul (hmeas.comp hcomp))).aestronglyMeasurable
    · rintro ⟨ζ, ζ'⟩
      simp only [Function.uncurry_apply_pair, G]
      by_cases h : ρ ζ = 0
      · simp [h]
      by_cases h' : ρ ζ' = 0
      · simp [h']
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hρ.2.1 ζ),
        abs_of_nonneg (hρ.2.1 ζ'), Real.norm_eq_abs]
      have hwb := hb _ (hmem ζ ζ' h h')
      have h1 := hρ.2.1 ζ
      have h2 := hρ.2.1 ζ'
      calc ρ ζ * (ρ ζ' * |w (y + s • ζ + ε • ζ')|) ≤ ρ ζ * (ρ ζ' * b) := by gcongr
        _ = ρ ζ * ρ ζ' * b := by ring
  have hL : arithmeticHyperbolic ρ s (arithmeticHyperbolic ρ ε w) y = ∫ ζ, ∫ ζ', G ζ ζ' := by
    simp only [arithmeticHyperbolic, G]
    congr 1
    funext ζ
    exact (integral_const_mul _ _).symm
  have hR : arithmeticHyperbolic ρ ε (arithmeticHyperbolic ρ s w) y = ∫ ζ', ∫ ζ, G ζ ζ' := by
    simp only [arithmeticHyperbolic, G]
    congr 1
    funext ζ'
    rw [← integral_const_mul]
    congr 1
    funext ζ
    rw [add_right_comm y (ε • ζ')]
    ring
  rw [hL, hR, integral_integral_swap hint]

theorem tendstoGt_26 {n : ℕ} {ρ : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) {f : Space n → ℝ}
    {z : Space n} {δ : ℝ} (hδ : 0 < δ) (hf : ContinuousOn f (ball z δ)) :
    Tendsto (fun ε => arithmeticHyperbolic ρ ε f z) (𝓝[>] 0) (𝓝 (f z)) := by
  have hcont : ContinuousAt f z := hf.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.mp hcont (η / 2) (half_pos hη)
  refine ⟨min δ δ₁, lt_min hδ hδ₁, fun ε hε hDerivativeIdentity_5 => ?_⟩
  have hε0 : 0 < ε := hε
  have hMinEqDistEq : ε < min δ δ₁ := by simpa [Real.dist_eq, abs_of_pos hε0] using hDerivativeIdentity_5
  have hint : Integrable (fun ζ => ρ ζ * f (z + ε • ζ)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (hasCompactSupportInProof_3 hρ).mul_right
    refine continuous_iff_continuousAt.mpr fun isOfFinOrderInProof_8 => ?_
    by_cases hζ : isOfFinOrderInProof_8 ∈ tsupport ρ
    · have hb : ‖isOfFinOrderInProof_8‖ < 1 := by simpa [mem_ball_zero_iff] using hρ.2.2.1 hζ
      have hz : z + ε • isOfFinOrderInProof_8 ∈ ball z δ :=
        ball_subset_ball (le_of_lt   (lt_of_lt_of_le hMinEqDistEq (min_le_left _ _))) (addMemBall hε0 hb)
      exact hρ.1.continuous.continuousAt.mul
        ((hf.continuousAt (isOpen_ball.mem_nhds hz)).comp (f := fun ζ => z + ε • ζ) (x := isOfFinOrderInProof_8)
          (by fun_prop))
    · have h0 : ρ =ᶠ[𝓝 isOfFinOrderInProof_8] 0 := notMem_tsupport_iff_eventuallyEq.mp hζ
      refine (continuousAt_const (y := (0 : ℝ))).congr (h0.mono fun x hx => ?_)
      simp only [Pi.zero_apply] at hx
      simp [hx]
  have heq : arithmeticHyperbolic ρ ε f z - f z = ∫ ζ, (ρ ζ * f (z + ε • ζ) - ρ ζ * f z) := by
    rw [integral_sub hint ((integrableInProof_14 hρ).mul_const _), integral_mul_const, hρ.2.2.2.1, one_mul]
    rfl
  have hle : ‖∫ ζ, (ρ ζ * f (z + ε • ζ) - ρ ζ * f z)‖ ≤ ∫ ζ, ρ ζ * (η / 2) := by
    refine norm_integral_le_of_norm_le ((integrableInProof_14 hρ).mul_const _) (Eventually.of_forall ?_)
    intro ζ
    by_cases h : ρ ζ = 0
    · simp [h]
    · rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hρ.2.1 ζ)]
      refine mul_le_mul_of_nonneg_left ?_ (hρ.2.1 ζ)
      have hm := addMemBall (y := z) hε0 (normLtOne_35 hρ h)
      have hd : dist (z + ε • ζ) z < δ₁ :=
        lt_of_lt_of_le (mem_ball.mp hm) (le_of_lt (lt_of_lt_of_le hMinEqDistEq (min_le_right _ _)))
      exact le_of_lt (by simpa [Real.dist_eq] using h₁ hd)
  rw [integral_mul_const, hρ.2.2.2.1, one_mul] at hle
  rw [Real.dist_eq, heq]
  exact lt_of_le_of_lt hle (half_lt_self hη)

end Arithmetic.Hyperbolic.TendstoNhdsWithinNhdsMeasurableOfTheory
