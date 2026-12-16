import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace Arithmetic.Hyperbolic

private lemma addIdentity_29 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    fderivInProof (f + g) y v = fderivInProof f y v + fderivInProof g y v := by
  have h1 : fderiv ℝ (f + g) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hfz hgzImpl
    exact fderiv_add (hfz.differentiableAt (by norm_num)) (hgzImpl.differentiableAt (by norm_num))
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold fderivInProof
  rw [h1.fderiv_eq, fderiv_add hf1 hg1]
  simp only [add_apply]
  ring

private lemma hderivHasDerivAtMem (hL : SpaceContDiffAtCondition) {n : ℕ} {Ω : Set (Space n)} {ρ : Space n → ℝ}
    (mvPowerSeriesPderiv : IsOpen Ω) (hρ : ContDiffOn ℝ ∞ ρ Ω) (hBallMembership_4 : ∀ y ∈ Ω, ∀ v, 0 ≤ fderivInProof ρ y v)
    (hcpt : ∀ a, IsCompact {y ∈ Ω | ρ y ≤ a}) (c : ℝ) : IsOpenContDiffOnCondition {y ∈ Ω | ρ y < c} := by
  set χ : ℝ → ℝ := fun t => (c - t)⁻¹
  have hderiv : ∀ t, t ≠ c → HasDerivAt χ (-(-1) / (c - t) ^ 2) t := fun t ht =>
    ((hasDerivAt_id t).const_sub c).inv (sub_ne_zero.2 (Ne.symm ht))
  have hOneBound_31 : ∀ t, t < c → 0 ≤ deriv χ t ∧ 0 ≤ deriv (deriv χ) t := by
    intro t ht
    have hct : 0 < c - t := sub_pos.2 ht
    refine ⟨?_, ?_⟩
    · rw [(hderiv t ht.ne).deriv]
      positivity
    · have heq : deriv χ =ᶠ[𝓝 t] fun s => ((c - s) ^ 2)⁻¹ := by
        filter_upwards [eventually_ne_nhds ht.ne] with s hs
        rw [(hderiv s hs).deriv]
        ring
      have hd : HasDerivAt (fun s => ((c - s) ^ 2)⁻¹)
          (-(2 * (c - t) ^ (2 - 1) * (-1)) / ((c - t) ^ 2) ^ 2) t :=
        (((hasDerivAt_id t).const_sub c).pow 2).inv (pow_ne_zero 2 hct.ne')
      rw [heq.deriv_eq, hd.deriv]
      have : 0 ≤ 2 * (c - t) ^ (2 - 1) := by positivity
      have : 0 ≤ ((c - t) ^ 2) ^ 2 := by positivity
      apply div_nonneg _ this
      linarith
  refine ⟨hρ.continuousOn.isOpen_inter_preimage mvPowerSeriesPderiv isOpen_Iio, fun y => χ (ρ y), ?_, ?_, ?_⟩
  · refine ((contDiffOn_const.sub (hρ.mono (sep_subset _ _))).inv ?_)
    intro y hy
    exact sub_ne_zero.2 (Ne.symm hy.2.ne)
  · intro y hy v
    have aevalInProof_88 : ContDiffAt ℝ 2 ρ y :=
      (hρ.contDiffAt (mvPowerSeriesPderiv.mem_nhds hy.1)).of_le (by simp)
    have hEqInProof_49 : ContDiffAt ℝ 2 χ (ρ y) :=
      (contDiffAt_const.sub contDiffAt_id).inv (sub_ne_zero.2 (Ne.symm hy.2.ne))
    have key := hL.2.2.1 (Space n) χ ρ y v aevalInProof_88 hEqInProof_49
    change 0 ≤ fderivInProof (χ ∘ ρ) y v
    rw [key]
    obtain ⟨h1, h2⟩ := hOneBound_31 (ρ y) hy.2
    have := hBallMembership_4 y hy.1 v
    positivity
  · intro a
    rcases le_or_gt a 0 with ha | ha
    · convert isCompact_empty
      ext y
      exact ⟨fun hy => absurd hy.2 (not_le.2 (lt_of_le_of_lt ha (inv_pos.2 (sub_pos.2 hy.1.2)))),
        fun hy => hy.elim⟩
    · convert hcpt (c - a⁻¹) using 1
      ext y
      constructor
      · rintro ⟨⟨hy, hyc⟩, hya⟩
        refine ⟨hy, ?_⟩
        have := (inv_le_comm₀ (sub_pos.2 hyc) ha).1 hya
        linarith
      · rintro ⟨hy, hya⟩
        have hia : 0 < a⁻¹ := inv_pos.2 ha
        have hyc : ρ y < c := by linarith
        refine ⟨⟨hy, hyc⟩, ?_⟩
        exact (inv_le_comm₀ (sub_pos.2 hyc) ha).2 (by linarith)

private lemma bBound_42 {n : ℕ} {ρ w : Space n → ℝ} {s B : ℝ} {y : Space n} (hρ : ContDiffTsupportCondition ρ)
    (hs : 0 < s) (hB : 0 ≤ B) (hw : ∀ z ∈ closedBall y s, w z ≤ B) : arithmeticHyperbolic ρ s w y ≤ B := by
  unfold arithmeticHyperbolic
  by_cases hint : Integrable (fun ζ => ρ ζ * w (y + s • ζ))
  · have integrableInProof_22 : Integrable ρ := Integrable.of_integral_ne_zero (by rw [hρ.2.2.2.1]; norm_num)
    calc ∫ ζ, ρ ζ * w (y + s • ζ) ≤ ∫ ζ, ρ ζ * B := by
          refine integral_mono hint (integrableInProof_22.mul_const B) (fun ζ => ?_)
          by_cases hζ : ρ ζ = 0
          · simp [hζ]
          · have hmem : ζ ∈ ball (0 : Space n) 1 := hρ.2.2.1 (subset_tsupport _ hζ)
            rw [mem_ball_zero_iff] at hmem
            have hz : y + s • ζ ∈ closedBall y s := by
              rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
              exact mul_le_of_le_one_right hs.le hmem.le
            exact mul_le_mul_of_nonneg_left (hw _ hz) (hρ.2.1 ζ)
      _ = B := by rw [integral_mul_const, hρ.2.2.2.1, one_mul]
  · rw [integral_undef hint]
    exact hB

private lemma atTopGt_7 (hH : SpaceIsOpenCondition) {n : ℕ} {Ω : Set (Space n)}
    {g : Space n → ℂ} {φ : Space n → ℝ} {W : ℕ → Space n → ℝ} {U : ℕ → Set (Space n)} {h : ℕ → Space n → ℂ}
    {M : ENNReal} (hM : M ≠ ⊤) (hg : ContinuousOn g Ω) (hφ : ContinuousOn φ Ω) (hU : ∀ k, IsOpen (U k))
    (hh : ∀ k, DifferentiableOn ℂ (h k) (U k))
    (hest : ∀ k, eNNRealLeMetric (U k) (fun y => ‖g y - h k y‖ ^ 2) (φ + W k) ≤ M)
    (hloc : ∀ y ∈ Ω, ∃ r > 0, closedBall y r ⊆ Ω ∧ ∃ B, ∀ᶠ k in atTop, ball y r ⊆ U k ∧ ∀ z ∈ ball y r, W k z ≤ B) :
    ∀ y ∈ Ω, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (h k) (ball y s) ∧ ∀ z ∈ ball y s, ‖h k z‖ ≤ b := by
  intro y hy
  obtain ⟨r, hr, hsub, B, logHeightLeFinrank⟩ := hloc y hy
  obtain ⟨expSym, hExpSymNonneg⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn (hg.mono hsub)
  obtain ⟨hLeInfIdentity, hWittVectorIdentity_10⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn (hφ.mono hsub)
  set V : ENNReal := volume (ball (0 : Space n) (r / 2)) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ (by linarith)).ne'
  have hTendstoIdentity : V ≠ ⊤ := measure_ball_lt_top.ne
  set c₁ : ENNReal := ENNReal.ofReal (2 * expSym ^ 2)
  set c₂ : ENNReal := ENNReal.ofReal (2 * Real.exp (hLeInfIdentity + B))
  set A : ENNReal := c₁ * volume (ball y r) + c₂ * M with hA
  have isIntegralInProof_181 : A ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM⟩
  refine ⟨r / 2, by linarith, Real.sqrt (A.toReal / V.toReal), ?_⟩
  filter_upwards [logHeightLeFinrank] with k ⟨hball, supportCoeff_38⟩
  have hExpBound_9 : ball y (r / 2) ⊆ U k := (ball_subset_ball (by linarith)).trans hball
  refine ⟨(hh k).mono hExpBound_9, fun z hz => ?_⟩
  have hBallEqBy_3 : ball z (r / 2) ⊆ ball y r := by
    refine ball_subset_ball' ?_
    have := mem_ball.1 hz
    linarith
  have spanUniv_33 := ((hH n (U k) (hU k)).1 (h k) (hh k)).2 z (r / 2) (by linarith) (hBallEqBy_3.trans hball)
  rw [Measure.addHaar_ball_center] at spanUniv_33
  have hptImpl : ∀ x ∈ ball y r, ENNReal.ofReal (‖h k x‖ ^ 2) ≤
      c₁ + c₂ * ENNReal.ofReal (‖g x - h k x‖ ^ 2 * Real.exp (-(φ + W k) x)) := by
    intro x hx
    have hxc : x ∈ closedBall y r := ball_subset_closedBall hx
    have hgx : ‖g x‖ ≤ expSym := hExpSymNonneg x hxc
    have sumSubtypeAddSumSubtype_2 : φ x ≤ hLeInfIdentity := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hWittVectorIdentity_10 x hxc)
    have hWx : W k x ≤ B := supportCoeff_38 x hx
    set d := ‖g x - h k x‖ ^ 2 with hd
    have hd0Impl : 0 ≤ d := by positivity
    have hsq : ‖h k x‖ ^ 2 ≤ 2 * expSym ^ 2 + 2 * d := by
      have h1 : ‖h k x‖ ≤ ‖g x‖ + ‖g x - h k x‖ := by
        have := norm_sub_le (g x) (g x - h k x)
        simpa using this
      have h2 : 0 ≤ ‖g x‖ := norm_nonneg _
      have e1 : ‖h k x‖ ^ 2 ≤ (‖g x‖ + ‖g x - h k x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have e2 : ‖g x‖ ^ 2 ≤ expSym ^ 2 := pow_le_pow_left₀ h2 hgx 2
      have e3Impl : (‖g x‖ + ‖g x - h k x‖) ^ 2 ≤ 2 * ‖g x‖ ^ 2 + 2 * ‖g x - h k x‖ ^ 2 := by
        nlinarith [sq_nonneg (‖g x‖ - ‖g x - h k x‖)]
      rw [hd]
      linarith
    have hexpImpl : d ≤ Real.exp (hLeInfIdentity + B) * (d * Real.exp (-(φ + W k) x)) := by
      have he : 1 ≤ Real.exp (hLeInfIdentity + B) * Real.exp (-(φ + W k) x) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        simp only [Pi.add_apply]
        linarith
      nlinarith
    calc ENNReal.ofReal (‖h k x‖ ^ 2)
        ≤ ENNReal.ofReal (2 * expSym ^ 2 + 2 * Real.exp (hLeInfIdentity + B) * (d * Real.exp (-(φ + W k) x))) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith
      _ = c₁ + c₂ * ENNReal.ofReal (d * Real.exp (-(φ + W k) x)) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := 2 * Real.exp (hLeInfIdentity + B)) (by positivity)]
  have hint : ∫⁻ x in ball z (r / 2), ENNReal.ofReal (‖h k x‖ ^ 2) ≤ A := by
    calc ∫⁻ x in ball z (r / 2), ENNReal.ofReal (‖h k x‖ ^ 2)
        ≤ ∫⁻ x in ball y r, ENNReal.ofReal (‖h k x‖ ^ 2) := lintegral_mono_set hBallEqBy_3
      _ ≤ ∫⁻ x in ball y r, (c₁ + c₂ * ENNReal.ofReal (‖g x - h k x‖ ^ 2 * Real.exp (-(φ + W k) x))) :=
          setLIntegral_mono' measurableSet_ball hptImpl
      _ = c₁ * volume (ball y r) +
            c₂ * ∫⁻ x in ball y r, ENNReal.ofReal (‖g x - h k x‖ ^ 2 * Real.exp (-(φ + W k) x)) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ A := by
          rw [hA]
          gcongr
          exact (lintegral_mono_set hball).trans (hest k)
  have hle : ENNReal.ofReal (‖h k z‖ ^ 2) ≤ A / V :=
    (ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inl hTendstoIdentity)).2 (spanUniv_33.trans hint)
  have hRealEqTrue : ‖h k z‖ ^ 2 ≤ A.toReal / V.toReal := by
    rw [← ENNReal.toReal_div]
    exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.div_ne_top isIntegralInProof_181 hV0)).1 hle
  calc ‖h k z‖ = Real.sqrt (‖h k z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (A.toReal / V.toReal) := Real.sqrt_le_sqrt hRealEqTrue

theorem differentiableOnConstENNReal : ArithmeticHyperbolicCondition_37 := by
  intro hL hH hS hW n Ω g F φ w mvPowerSeriesPderiv hw hD
  obtain ⟨isOpenInProof_37, ρ, hρ, hPowEqPowLePowOfLeOne, continuousInProof_99⟩ := mvPowerSeriesPderiv
  obtain ⟨⟨b, hb⟩, hValuationIdentity_2⟩ := hS n
  have hSEqRange := hValuationIdentity_2 Ω w b isOpenInProof_37 hw hb
  by_cases hM : eNNRealLeMetric Ω F (w + φ) = ⊤
  · exact ⟨0, differentiableOn_const 0, by rw [hM, ENNReal.mul_top two_ne_zero]; exact le_top⟩
  obtain ⟨hgs, hasCompactSupportInProof_6, hFc, symplecticGroupInProof_20⟩ := hD
  have hContinuousOnIdentity_8 : ContinuousOn ρ Ω := hρ.continuousOn
  have hopen : ∀ c : ℝ, IsOpen {y ∈ Ω | ρ y < c} := fun c => hContinuousOnIdentity_8.isOpen_inter_preimage isOpenInProof_37 isOpen_Iio
  have hδ : ∀ k : ℕ, ∃ δ > 0, cthickening δ {y ∈ Ω | ρ y ≤ k + 1} ⊆ Ω := fun k =>
    (continuousInProof_99 _).exists_cthickening_subset_open isOpenInProof_37 (sep_subset _ _)
  choose δ hValuationEqZeroLtIff hSubIdentity_11 using hδ
  set s : ℕ → ℝ := fun k => min (δ k) (1 / ((k : ℝ) + 1)) with hs_defImpl
  have hSqrtPosIdentity : ∀ k, 0 < s k := fun k => lt_min (hValuationEqZeroLtIff k) (by positivity)
  have hs0 : Tendsto s atTop (𝓝 0) :=
    squeeze_zero (fun k => (hSqrtPosIdentity k).le) (fun k => min_le_right _ _) tendsto_one_div_add_atTop_nhds_zero_nat
  have hClosedBallIdentity_3 : ∀ k : ℕ, ∀ y ∈ Ω, ρ y < k + 1 → closedBall y (s k) ⊆ Ω := fun k y hy aevalInProof_88 =>
    ((closedBall_subset_cthickening (show y ∈ {y ∈ Ω | ρ y ≤ (k : ℝ) + 1} from ⟨hy, aevalInProof_88.le⟩) _).trans (cthickening_mono (min_le_left _ _) _)).trans (hSubIdentity_11 k)
  set W : ℕ → Space n → ℝ := fun k => arithmeticHyperbolic b (s k) w with spaceInProof_39
  have hAddStrictBound_6 : ∀ (k : ℕ) (y : Space n), y ∈ Ω → ρ y < k + 1 →
      ContDiffAt ℝ ∞ (W k) y ∧ w y ≤ W k y ∧ ∀ v, 0 ≤ fderivInProof (W k) y v := fun k y hy aevalInProof_88 =>
    hSEqRange.2 (s k) (hSqrtPosIdentity k) y (hClosedBallIdentity_3 k y hy aevalInProof_88)
  have step : ∀ k : ℕ, ∃ h : Space n → ℂ, DifferentiableOn ℂ h (interior {y ∈ Ω | ρ y ≤ k}) ∧
      eNNRealLeMetric (interior {y ∈ Ω | ρ y ≤ k}) (fun y => ‖g y - h y‖ ^ 2) (φ + W k) ≤ 2 * eNNRealLeMetric Ω F (w + φ) := by
    intro k
    have hsub : {y ∈ Ω | ρ y < k + 1} ⊆ Ω := sep_subset _ _
    have hdom : ContDiffOnContinuousOnCondition {y ∈ Ω | ρ y < k + 1} g F (φ + W k) := by
      refine ⟨hgs.mono hsub, (hasCompactSupportInProof_6.mono hsub).add fun y hy => (hAddStrictBound_6 k y hy.1 hy.2).1.contDiffWithinAt,
        hFc.mono hsub, fun y hy => ⟨(symplecticGroupInProof_20 y hy.1).1, fun v => ?_⟩⟩
      have hContDiffAtIdentity_3 : ContDiffAt ℝ 2 φ y := (hasCompactSupportInProof_6.contDiffAt (isOpenInProof_37.mem_nhds hy.1)).of_le (by simp)
      have hWyImpl : ContDiffAt ℝ 2 (W k) y := (hAddStrictBound_6 k y hy.1 hy.2).1.of_le (by simp)
      rw [addIdentity_29 hContDiffAtIdentity_3 hWyImpl]
      have h1 := (symplecticGroupInProof_20 y hy.1).2 v
      have h2 := (hAddStrictBound_6 k y hy.1 hy.2).2.2 v
      exact ⟨by linarith [h1.1], h1.2.trans (mul_le_mul_of_nonneg_left (by linarith) (symplecticGroupInProof_20 y hy.1).1)⟩
    obtain ⟨h, hd, he⟩ := hW n {y ∈ Ω | ρ y < k + 1} {y ∈ Ω | ρ y ≤ k} g F (φ + W k)
      (hderivHasDerivAtMem hL isOpenInProof_37 hρ hPowEqPowLePowOfLeOne continuousInProof_99 _) (continuousInProof_99 _) (fun y hy => ⟨hy.1, by linarith [hy.2]⟩) hdom
    refine ⟨h, hd, he.trans ?_⟩
    gcongr
    calc eNNRealLeMetric {y ∈ Ω | ρ y < k + 1} F (φ + W k) ≤ eNNRealLeMetric {y ∈ Ω | ρ y < k + 1} F (w + φ) := by
          refine setLIntegral_mono' (hopen _).measurableSet fun y hy => ENNReal.ofReal_le_ofReal ?_
          have := (hAddStrictBound_6 k y hy.1 hy.2).2.1
          simp only [Pi.add_apply]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (symplecticGroupInProof_20 y hy.1).1
      _ ≤ eNNRealLeMetric Ω F (w + φ) := lintegral_mono_set hsub
  choose h t2SpaceInProof_4 hest using step
  have hUsubImpl : ∀ k : ℕ, {y ∈ Ω | ρ y < k} ⊆ interior {y ∈ Ω | ρ y ≤ k} := fun k =>
    interior_maximal (fun y hy => ⟨hy.1, hy.2.le⟩) (hopen _)
  have hloc : ∀ y ∈ Ω, ∃ r > 0, closedBall y r ⊆ Ω ∧ ∃ B, ∀ᶠ k : ℕ in atTop,
      ball y r ⊆ interior {y ∈ Ω | ρ y ≤ k} ∧ ∀ z ∈ ball y r, W k z ≤ B := by
    intro y hy
    obtain ⟨r, hr, hAevalAeval⟩ := nhds_basis_closedBall.mem_iff.1 (isOpenInProof_37.mem_nhds hy)
    have hExpBound_9 : closedBall y (r / 2) ⊆ closedBall y r := closedBall_subset_closedBall (half_le_self hr.le)
    refine ⟨r / 2, half_pos hr, hExpBound_9.trans hAevalAeval, ?_⟩
    have hK : IsCompact (closedBall y r) := isCompact_closedBall y r
    obtain ⟨wMembership_2, hLogBound_49⟩ := (hw.1.1.mono hAevalAeval).bddAbove_of_isCompact hK
    obtain ⟨mvPowerSeries_11, hBddAboveImageMono⟩ := hK.bddAbove_image (hContinuousOnIdentity_8.mono hAevalAeval)
    refine ⟨max wMembership_2 0, ?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop mvPowerSeries_11,
      hs0.eventually (gt_mem_nhds (half_pos hr))] with k hk1Impl hk2Impl
    refine ⟨fun z hz => hUsubImpl k ?_, fun z hz => ?_⟩
    · have hAdjoinMembership_2 : z ∈ closedBall y r := hExpBound_9 (ball_subset_closedBall hz)
      exact ⟨hAevalAeval hAdjoinMembership_2, (hBddAboveImageMono (mem_image_of_mem ρ hAdjoinMembership_2)).trans_lt hk1Impl⟩
    · refine bBound_42 hb (hSqrtPosIdentity k) (le_max_right _ _) fun x hx => ?_
      have hxK : x ∈ closedBall y r := by
        rw [mem_closedBall] at hx ⊢
        rw [mem_ball] at hz
        linarith [dist_triangle x z y]
      exact (hLogBound_49 (mem_image_of_mem w hxK)).trans (le_max_left _ _)
  have hbdImpl := atTopGt_7 hH (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hM) hgs.continuousOn hasCompactSupportInProof_6.continuousOn
    (fun k => isOpen_interior) t2SpaceInProof_4 hest hloc
  obtain ⟨H, σ, hσ, differentiableOnBall_4, hconv⟩ := (hH n Ω isOpenInProof_37).2 h hbdImpl
  refine ⟨H, differentiableOnBall_4, ?_⟩
  set G : ℕ → Space n → ℝ≥0∞ := fun k => {y ∈ Ω | ρ y < k}.indicator
    fun y => ENNReal.ofReal (‖g y - h k y‖ ^ 2 * Real.exp (-(φ y + W k y))) with circleMapInProof_7
  have hAEMeasurableIdentity : ∀ k, AEMeasurable (G (σ k)) (volume.restrict Ω) := by
    intro k
    refine ((aemeasurable_indicator_iff (hopen _).measurableSet).2 ?_).mono_measure Measure.restrict_le_self
    refine ContinuousOn.aemeasurable (ENNReal.continuous_ofReal.comp_continuousOn ?_) (hopen _).measurableSet
    have hWcImpl : ContinuousOn (W (σ k)) {y ∈ Ω | ρ y < (σ k : ℕ)} := fun y hy =>
      (hAddStrictBound_6 (σ k) y hy.1 (by linarith [hy.2])).1.continuousAt.continuousWithinAt
    exact (((hgs.continuousOn.mono (sep_subset _ _)).sub ((t2SpaceInProof_4 (σ k)).continuousOn.mono (hUsubImpl _))).norm.pow 2).mul
      (Real.continuous_exp.comp_continuousOn ((hasCompactSupportInProof_6.continuousOn.mono (sep_subset _ _)).add hWcImpl).neg)
  have hlim : ∀ y ∈ Ω, Tendsto (fun k => G (σ k) y) atTop
      (𝓝 (ENNReal.ofReal (‖g y - H y‖ ^ 2 * Real.exp (-(w + φ) y)))) := by
    intro y hy
    have onePoint_32 : Tendsto (fun k => ((σ k : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop
    have logHeightLeFinrank : (fun k => ENNReal.ofReal (‖g y - h (σ k) y‖ ^ 2 * Real.exp (-(φ y + W (σ k) y))))
        =ᶠ[atTop] fun k => G (σ k) y := by
      filter_upwards [onePoint_32.eventually_gt_atTop (ρ y)] with k hk
      exact (indicator_of_mem (show y ∈ {y ∈ Ω | ρ y < (σ k : ℕ)} from ⟨hy, hk⟩)
        (fun y => ENNReal.ofReal (‖g y - h (σ k) y‖ ^ 2 * Real.exp (-(φ y + W (σ k) y))))).symm
    refine Tendsto.congr' logHeightLeFinrank (ENNReal.tendsto_ofReal ?_)
    have hSBound_9 : Tendsto (fun k => s (σ k)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hs0.comp hσ.tendsto_atTop, Eventually.of_forall fun k => hSqrtPosIdentity _⟩
    have hWt : Tendsto (fun k => W (σ k) y) atTop (𝓝 (w y)) := (hSEqRange.1 y hy).comp hSBound_9
    have hFinrankIdentity : Tendsto (fun k => h (σ k) y) atTop (𝓝 (H y)) := hconv.tendsto_at hy
    have := ((tendsto_const_nhds (x := g y)).sub hFinrankIdentity).norm.pow 2 |>.mul
      ((Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds (x := φ y)).add hWt).neg)
    rw [show -(w + φ) y = -(φ y + w y) by simp [add_comm]]
    exact this
  calc eNNRealLeMetric Ω (fun y => ‖g y - H y‖ ^ 2) (w + φ) = ∫⁻ y in Ω, liminf (fun k => G (σ k) y) atTop :=
        setLIntegral_congr_fun isOpenInProof_37.measurableSet fun y hy => ((hlim y hy).liminf_eq).symm
    _ ≤ liminf (fun k => ∫⁻ y in Ω, G (σ k) y) atTop := lintegral_liminf_le' hAEMeasurableIdentity
    _ ≤ liminf (fun _ : ℕ => 2 * eNNRealLeMetric Ω F (w + φ)) atTop := liminf_le_liminf (Eventually.of_forall fun k => ?_)
    _ = 2 * eNNRealLeMetric Ω F (w + φ) := liminf_const _
  calc ∫⁻ y in Ω, G (σ k) y ≤ ∫⁻ y, G (σ k) y := setLIntegral_le_lintegral _ _
    _ = ∫⁻ y in {y ∈ Ω | ρ y < (σ k : ℕ)},
        ENNReal.ofReal (‖g y - h (σ k) y‖ ^ 2 * Real.exp (-(φ y + W (σ k) y))) :=
      lintegral_indicator (hopen _).measurableSet _
    _ ≤ ∫⁻ y in interior {y ∈ Ω | ρ y ≤ (σ k : ℕ)},
        ENNReal.ofReal (‖g y - h (σ k) y‖ ^ 2 * Real.exp (-(φ y + W (σ k) y))) := lintegral_mono_set (hUsubImpl _)
    _ ≤ 2 * eNNRealLeMetric Ω F (w + φ) := hest (σ k)

end Arithmetic.Hyperbolic
