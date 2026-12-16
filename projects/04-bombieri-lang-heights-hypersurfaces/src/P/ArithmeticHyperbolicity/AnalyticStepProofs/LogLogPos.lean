import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Real intervalIntegral
open scoped ENNReal

namespace Arithmetic.Hyperbolic

private theorem normLeDetIdentity_2 {N : ℕ} (v : Space N) : ‖v‖ ^ 2 ≤ detIdentity v := by
  have h0 : 0 ≤ detIdentity v := Finset.sum_nonneg fun i _ => by positivity
  have hle : ‖v‖ ≤ Real.sqrt (detIdentity v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (detIdentity v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = detIdentity v := Real.sq_sqrt h0

private theorem detIdentityLeNorm_5 {N : ℕ} (v : Space N) : detIdentity v ≤ N * ‖v‖ ^ 2 := by
  unfold detIdentity
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

private theorem valuePos_31 {N : ℕ} {v : Space N} (hvImpl : v ≠ 0) : 0 < detIdentity v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hvImpl
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.2 hi) 2⟩

private theorem continuousDetIdentity {N : ℕ} : Continuous (detIdentity : Space N → ℝ) := by
  unfold detIdentity
  fun_prop

private theorem continuousOnGtDetIdentity_2 {N : ℕ} {X : ℂ → Space N} {a : ℂ} {s : ℝ}
    (hX : DifferentiableOn ℂ X (ball a s)) (h0 : ∀ z ∈ ball a s, X z ≠ 0) :
    ContinuousOn (fun z => detIdentity (deriv X z) / detIdentity (X z)) (ball a s) := by
  have hd : ContinuousOn (deriv X) (ball a s) := (hX.deriv isOpen_ball).continuousOn
  exact (continuousDetIdentity.comp_continuousOn hd).div (continuousDetIdentity.comp_continuousOn hX.continuousOn)
    fun z hz => (valuePos_31 (h0 z hz)).ne'

private theorem continuousOnGtDetIdentity_4 {N : ℕ} {X : ℂ → Space N} {a : ℂ} {s q : ℝ}
    (hX : DifferentiableOn ℂ X (ball a s)) (h0 : ∀ z ∈ ball a s, X z ≠ 0) (hqs : q < s) :
    ContinuousOn (fun ρ => ρ * ∫ θ in (-π)..π,
      detIdentity (deriv X (circleMap a ρ θ)) / detIdentity (X (circleMap a ρ θ))) (Icc 0 q) := by
  rcases lt_or_ge q 0 with hq | hq
  · rw [Icc_eq_empty (by linarith)]
    exact continuousOn_empty _
  set r : ℝ → ℝ := fun ρ => max 0 (min q ρ) with hr
  have hrc : Continuous r := by fun_prop
  have hmem : ∀ p : ℝ × ℝ, circleMap a (r p.1) p.2 ∈ ball a s := by
    intro p
    rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero]
    have h1 : 0 ≤ r p.1 := le_max_left _ _
    have h2 : r p.1 ≤ q := max_le hq (min_le_left _ _)
    rw [abs_of_nonneg h1]
    linarith
  have hg : Continuous fun p : ℝ × ℝ => circleMap a (r p.1) p.2 := by
    simp only [circleMap]
    fun_prop
  have hF : Continuous fun p : ℝ × ℝ =>
      detIdentity (deriv X (circleMap a (r p.1) p.2)) / detIdentity (X (circleMap a (r p.1) p.2)) :=
    (continuousOnGtDetIdentity_2 hX h0).comp_continuous hg hmem
  have hI : Continuous fun ρ => ρ * ∫ θ in (-π)..π,
      detIdentity (deriv X (circleMap a (r ρ) θ)) / detIdentity (X (circleMap a (r ρ) θ)) :=
    continuous_id.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun ρ θ => detIdentity (deriv X (circleMap a (r ρ) θ)) / detIdentity (X (circleMap a (r ρ) θ)))
      hF _ _)
  refine hI.continuousOn.congr fun ρ hρ => ?_
  have : r ρ = ρ := by
    simp only [hr]
    rw [min_eq_right hρ.2, max_eq_right hρ.1]
  simp only [this]

private theorem integralBound_33 {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ θ in (-π)..π, g θ) ^ 2 ≤ 2 * π * ∫ θ in (-π)..π, g θ ^ 2 := by
  set A := ∫ θ in (-π)..π, g θ
  set m := A / (2 * π)
  have hπ : 0 < π := Real.pi_pos
  have hnn : 0 ≤ ∫ θ in (-π)..π, (g θ - m) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun θ _ => sq_nonneg _
  have hexpImpl : ∫ θ in (-π)..π, (g θ - m) ^ 2 =
      (∫ θ in (-π)..π, g θ ^ 2) - 2 * m * A + m ^ 2 * (2 * π) := by
    have e : ∀ θ, (g θ - m) ^ 2 = (g θ ^ 2 - 2 * m * g θ) + m ^ 2 := fun θ => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul]
    · simp only [intervalIntegral.integral_const, smul_eq_mul]
      ring
    all_goals first
      | exact (hg.pow 2).intervalIntegrable _ _
      | exact (continuous_const.mul hg).intervalIntegrable _ _
      | exact ((hg.pow 2).sub (continuous_const.mul hg)).intervalIntegrable _ _
      | exact continuous_const.intervalIntegrable _ _
  rw [hexpImpl] at hnn
  have hm2Impl : m * (2 * π) = A := by
    simp only [m]
    field_simp
  have h1 : m ^ 2 * (2 * π) = m * A := by rw [← hm2Impl]; ring
  have h2 : m * A ≤ ∫ θ in (-π)..π, g θ ^ 2 := by linarith
  calc A ^ 2 = m * A * (2 * π) := by rw [← hm2Impl]; ring
    _ ≤ (∫ θ in (-π)..π, g θ ^ 2) * (2 * π) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 * π * ∫ θ in (-π)..π, g θ ^ 2 := by ring

private theorem detIdentityLeBall {N : ℕ} {X : ℂ → Space N} {a : ℂ} {s q : ℝ}
    (hX : DifferentiableOn ℂ X (ball a s)) (h0 : ∀ z ∈ ball a s, X z ≠ 0) (hq : 0 ≤ q) (hqs : q < s)
    (hint : IntegrableOn (fun z => detIdentity (deriv X z) / detIdentity (X z)) (ball a s)) :
    ∫ ρ in (0)..q, ρ * ∫ θ in (-π)..π, detIdentity (deriv X (circleMap a ρ θ)) / detIdentity (X (circleMap a ρ θ)) ≤
      ∫ z in ball a s, detIdentity (deriv X z) / detIdentity (X z) := by
  classical
  set F : ℂ → ℝ := fun z => detIdentity (deriv X z) / detIdentity (X z) with hArgIdentity
  have hFc : ContinuousOn F (ball a s) := continuousOnGtDetIdentity_2 hX h0
  have hF0 : ∀ z, 0 ≤ F z := fun z =>
    div_nonneg (Finset.sum_nonneg fun i _ => by positivity) (Finset.sum_nonneg fun i _ => by positivity)
  have hsub : closedBall a q ⊆ ball a s := closedBall_subset_ball hqs
  set f1 : ℂ → ℝ≥0∞ := (closedBall a q).indicator (fun z => ENNReal.ofReal (F z)) with hf1
  have hMeasurableEqBy_2 : Measurable f1 := by
    have := ContinuousOn.measurable_piecewise (f := fun z => ENNReal.ofReal (F z))
      (g := fun _ => (0 : ℝ≥0∞)) (s := closedBall a q)
      (ENNReal.continuous_ofReal.comp_continuousOn (hFc.mono hsub)) continuousOn_const
      measurableSet_closedBall
    convert this using 1
    funext z
    simp only [hf1, Set.indicator, Set.piecewise]
  have hsymm : Continuous fun p : ℝ × ℝ => Complex.polarCoord.symm p := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hIoiEqENNReal : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      ENNReal.ofReal p.1 * f1 (a + Complex.polarCoord.symm p) =
        ∫⁻ z in closedBall a q, ENNReal.ofReal (F z) := by
    have := Complex.lintegral_comp_polarCoord_symm (fun w => f1 (a + w))
    rw [polarCoord_target] at this
    simp only [smul_eq_mul] at this
    rw [this, lintegral_add_left_eq_self (fun z => f1 z) a, lintegral_indicator measurableSet_closedBall]
  have hprodImpl : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      ENNReal.ofReal p.1 * f1 (a + Complex.polarCoord.symm p) =
        ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal ρ * f1 (a + Complex.polarCoord.symm (ρ, θ)) := by
    rw [Measure.volume_eq_prod, setLIntegral_prod]
    exact ((ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hMeasurableEqBy_2.comp (measurable_const.add hsymm.measurable))).aemeasurable
  have hptImpl : ∀ ρ θ : ℝ, a + Complex.polarCoord.symm (ρ, θ) = circleMap a ρ θ := by
    intro ρ θ
    simp [circleMap, Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  have hcont : ∀ ρ, 0 ≤ ρ → ρ ≤ q → Continuous fun θ => F (circleMap a ρ θ) := fun ρ hHcontContinuous hBoundedDegreeIdentity_4 =>
    hFc.comp_continuous (continuous_circleMap a ρ) fun θ =>
      hsub (closedBall_subset_closedBall hBoundedDegreeIdentity_4 (circleMap_mem_closedBall a hHcontContinuous θ))
  have hinner : ∀ ρ ∈ Ioc (0 : ℝ) q,
      ENNReal.ofReal (ρ * ∫ θ in (-π)..π, F (circleMap a ρ θ)) =
        ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ * f1 (a + Complex.polarCoord.symm (ρ, θ)) := by
    rintro ρ ⟨hρ, hBoundedDegreeIdentity_4⟩
    have hmem : ∀ θ, circleMap a ρ θ ∈ closedBall a q := fun θ =>
      closedBall_subset_closedBall hBoundedDegreeIdentity_4 (circleMap_mem_closedBall a hρ.le θ)
    simp_rw [hptImpl, hf1, indicator_of_mem (hmem _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hρ.le,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal]
    · exact ((hcont ρ hρ.le hBoundedDegreeIdentity_4).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    · exact Eventually.of_forall fun θ => hF0 _
  have hh : ContinuousOn (fun ρ => ρ * ∫ θ in (-π)..π, F (circleMap a ρ θ)) (Icc 0 q) :=
    continuousOnGtDetIdentity_4 hX h0 hqs
  have hBallEqSetIntegralNonneg : 0 ≤ ∫ z in ball a s, F z := setIntegral_nonneg measurableSet_ball fun z _ => hF0 z
  rw [← ENNReal.ofReal_le_ofReal_iff hBallEqSetIntegralNonneg, intervalIntegral.integral_of_le hq,
    ofReal_integral_eq_lintegral_ofReal, ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun z => hF0 z)]
  · calc ∫⁻ ρ in Ioc 0 q, ENNReal.ofReal (ρ * ∫ θ in (-π)..π, F (circleMap a ρ θ))
        = ∫⁻ ρ in Ioc 0 q, ∫⁻ θ in Ioo (-π) π,
            ENNReal.ofReal ρ * f1 (a + Complex.polarCoord.symm (ρ, θ)) :=
          setLIntegral_congr_fun measurableSet_Ioc hinner
      _ ≤ ∫⁻ ρ in Ioi 0, ∫⁻ θ in Ioo (-π) π,
            ENNReal.ofReal ρ * f1 (a + Complex.polarCoord.symm (ρ, θ)) :=
          lintegral_mono_set Ioc_subset_Ioi_self
      _ = ∫⁻ z in closedBall a q, ENNReal.ofReal (F z) := by rw [← hprodImpl, hIoiEqENNReal]
      _ ≤ ∫⁻ z in ball a s, ENNReal.ofReal (F z) := lintegral_mono_set hsub
  · exact (hh.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun ρ hρ => ?_
    exact mul_nonneg hρ.1.le (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
      fun θ _ => hF0 _)

private theorem derivBound_5 {N : ℕ} {X : ℂ → Space N} {a : ℂ} {s ρ : ℝ}
    (hX : DifferentiableOn ℂ X (ball a s)) (h0 : ∀ z ∈ ball a s, X z ≠ 0) (hρ : 0 < ρ) (hLogEqS : ρ < s)
    (hℓ : ∫ θ in (-π)..π, ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖ ≤ 1 / 4) :
    ‖deriv X a‖ * ρ ≤
      2 * (∫ θ in (-π)..π, ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖) * ‖X a‖ := by
  set ℓ := ∫ θ in (-π)..π, ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖ with contDiffAtInProof_19
  have hball : closedBall a ρ ⊆ ball a s := closedBall_subset_ball hLogEqS
  have hγ : ∀ θ, circleMap a ρ θ ∈ ball a s := fun θ =>
    hball (circleMap_mem_closedBall a hρ.le θ)
  have hXc : ContinuousOn X (ball a s) := hX.continuousOn
  have indepInProof_47 : ContinuousOn (deriv X) (ball a s) := (hX.deriv isOpen_ball).continuousOn
  have hContinuousIdentity_16 : Continuous fun θ => X (circleMap a ρ θ) :=
    hXc.comp_continuous (continuous_circleMap a ρ) hγ
  have hContinuousOnIdentity_10 : Continuous fun θ => deriv X (circleMap a ρ θ) :=
    indepInProof_47.comp_continuous (continuous_circleMap a ρ) hγ
  have hNeInProof : ∀ θ, ‖X (circleMap a ρ θ)‖ ≠ 0 := fun θ => norm_ne_zero_iff.2 (h0 _ (hγ θ))
  have hg_cont : Continuous fun θ => ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖ :=
    (continuous_const.mul hContinuousOnIdentity_10.norm).div hContinuousIdentity_16.norm hNeInProof
  have hDerivIdentity_8 : ∀ θ, 0 ≤ ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖ := fun θ => by
    positivity
  have hValueNonneg_25 : 0 ≤ ℓ := intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun θ _ => hDerivIdentity_8 θ
  have hderiv : ∀ θ, HasDerivAt (fun t => X (circleMap a ρ t))
      ((circleMap 0 ρ θ * I) • deriv X (circleMap a ρ θ)) θ := fun θ =>
    ((hX.differentiableAt (isOpen_ball.mem_nhds (hγ θ))).hasDerivAt).scomp θ
      (hasDerivAt_circleMap a ρ θ)
  have hCircleMapIdentity_6 : ∀ θ, ‖(circleMap 0 ρ θ * I) • deriv X (circleMap a ρ θ)‖ =
      ρ * ‖deriv X (circleMap a ρ θ)‖ := fun θ => by
    rw [norm_smul, norm_mul, norm_circleMap_zero, norm_I, mul_one, abs_of_pos hρ]
  have hContinuousIdentity_23 : Continuous fun θ => (circleMap 0 ρ θ * I) • deriv X (circleMap a ρ θ) :=
    ((continuous_circleMap 0 ρ).mul continuous_const).smul hContinuousOnIdentity_10
  obtain ⟨hSubmoduleMembership_3, hMatrixIdentity_14, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith [pi_pos]))
    (hContinuousIdentity_16.norm.continuousOn (s := Icc (-π) π))
  set M := ‖X (circleMap a ρ hSubmoduleMembership_3)‖ with hM
  set c := X (circleMap a ρ (-π)) with hc
  have hvar : ∀ θ ∈ Icc (-π) π, ‖X (circleMap a ρ θ) - c‖ ≤ M * ℓ := by
    intro θ hθ
    have hle : -π ≤ θ := hθ.1
    have hIntervalIntegralIdentity := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := θ)
      (fun t _ => hderiv t) (hContinuousIdentity_23.intervalIntegrable _ _)
    rw [← hIntervalIntegralIdentity]
    calc ‖∫ t in (-π)..θ, (circleMap 0 ρ t * I) • deriv X (circleMap a ρ t)‖
        ≤ ∫ t in (-π)..θ, ‖(circleMap 0 ρ t * I) • deriv X (circleMap a ρ t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle
      _ ≤ ∫ t in (-π)..θ, M * (ρ * ‖deriv X (circleMap a ρ t)‖ / ‖X (circleMap a ρ t)‖) := by
          apply intervalIntegral.integral_mono_on hle (hContinuousIdentity_23.norm.intervalIntegrable _ _)
            ((continuous_const.mul hg_cont).intervalIntegrable _ _)
          intro t ht
          rw [hCircleMapIdentity_6]
          show ρ * ‖deriv X (circleMap a ρ t)‖ ≤
            M * (ρ * ‖deriv X (circleMap a ρ t)‖ / ‖X (circleMap a ρ t)‖)
          have htm : ‖X (circleMap a ρ t)‖ ≤ M :=
            hmax (show t ∈ Icc (-π) π from ⟨ht.1, ht.2.trans hθ.2⟩)
          have hpos : 0 < ‖X (circleMap a ρ t)‖ := lt_of_le_of_ne (norm_nonneg _) (hNeInProof t).symm
          rw [mul_div_assoc', le_div_iff₀ hpos]
          have hd0Impl : 0 ≤ ρ * ‖deriv X (circleMap a ρ t)‖ := by positivity
          nlinarith
      _ ≤ ∫ t in (-π)..π, M * (ρ * ‖deriv X (circleMap a ρ t)‖ / ‖X (circleMap a ρ t)‖) := by
          apply intervalIntegral.integral_mono_interval le_rfl hle hθ.2
          · exact Filter.Eventually.of_forall fun t => mul_nonneg (norm_nonneg _) (hDerivIdentity_8 t)
          · exact (continuous_const.mul hg_cont).intervalIntegrable _ _
      _ = M * ℓ := by rw [intervalIntegral.integral_const_mul]
  have hNormEqBy_41 : M ≤ 4 / 3 * ‖c‖ := by
    have h1 := hvar hSubmoduleMembership_3 hMatrixIdentity_14
    have h2 : M ≤ ‖c‖ + M * ℓ := by
      calc M = ‖c + (X (circleMap a ρ hSubmoduleMembership_3) - c)‖ := by rw [add_sub_cancel]
        _ ≤ ‖c‖ + ‖X (circleMap a ρ hSubmoduleMembership_3) - c‖ := norm_add_le _ _
        _ ≤ ‖c‖ + M * ℓ := by linarith
    have hM0Impl : 0 ≤ M := norm_nonneg _
    nlinarith
  set D := 4 / 3 * ‖c‖ * ℓ with hD
  have hMetricIdentity_6 : ∀ z ∈ sphere a ρ, ‖X z - c‖ ≤ D := by
    intro z hz
    have hza : ‖z - a‖ = ρ := by simpa [dist_eq_norm] using hz
    have hz' : circleMap a ρ (arg (z - a)) = z := by
      rw [circleMap, ← hza, norm_mul_exp_arg_mul_I]; ring
    rw [← hz']
    calc _ ≤ M * ℓ := hvar _ ⟨(neg_pi_lt_arg _).le, arg_le_pi _⟩
      _ ≤ D := by rw [hD]; exact mul_le_mul_of_nonneg_right hNormEqBy_41 hValueNonneg_25
  have hDiffContOnClEqBy : DiffContOnCl ℂ (fun z => X z - c) (ball a ρ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball a hρ.ne']
    exact (hX.mono hball).sub_const c
  have hFrontierEqSphere : frontier (ball a ρ) = sphere a ρ := frontier_ball a hρ.ne'
  have hRangeInclusion : ‖X a - c‖ ≤ D :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hDiffContOnClEqBy
      (fun z hz => hMetricIdentity_6 z (hFrontierEqSphere ▸ hz)) (subset_closure (mem_ball_self hρ))
  have auxInProof : ‖deriv (fun z => X z - c) a‖ ≤ D / ρ :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hDiffContOnClEqBy hMetricIdentity_6
  rw [deriv_sub_const] at auxInProof
  have h1 : ‖deriv X a‖ * ρ ≤ D := (le_div_iff₀ hρ).1 auxInProof
  have h2 : ‖c‖ - ‖X a‖ ≤ D := by
    have := norm_sub_norm_le c (X a)
    rw [norm_sub_rev] at this
    linarith
  have hc0 : 0 ≤ ‖c‖ := norm_nonneg _
  have h3 : 2 / 3 * ‖c‖ ≤ ‖X a‖ := by nlinarith
  calc ‖deriv X a‖ * ρ ≤ D := h1
    _ = 2 * ℓ * (2 / 3 * ‖c‖) := by rw [hD]; ring
    _ ≤ 2 * ℓ * ‖X a‖ := mul_le_mul_of_nonneg_left h3 (by positivity)

theorem logLogPos_8 : SpaceDifferentiableOnCondition := by
  intro N L
  set K : ℕ := ⌈32 * π * N * L / Real.log 2⌉₊ + 1 with hLogIdentity_4
  have differentiableOnEqExp : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK1 : (1 : ℝ) ≤ K := by simp [hLogIdentity_4]
  have hKL : 32 * π * N * L / Real.log 2 ≤ K := by
    rw [hLogIdentity_4]; push_cast; linarith [Nat.le_ceil (32 * π * N * L / Real.log 2)]
  refine ⟨8 * π * N ^ 2 * 4 ^ (K + 1) / (K * Real.log 2), ?_⟩
  intro X a s hs hX h0 hint hL
  have ha : a ∈ ball a s := mem_ball_self hs
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; exact absurd (Subsingleton.elim _ _) (h0 a ha)
    · exact hN
  have hLogBound : (0 : ℝ) < N := by exact_mod_cast hN
  set F : ℂ → ℝ := fun z => detIdentity (deriv X z) / detIdentity (X z) with hF
  set E := ∫ z in ball a s, F z with hE
  set G : ℝ → ℝ := fun ρ => ρ * ∫ θ in (-π)..π, F (circleMap a ρ θ) with hG
  set q := s / 2 with rangePolynomial_2
  set p := s / 2 ^ (K + 1) with hSpanIdentity
  have hq0Impl : 0 < q := by positivity
  have hp0 : 0 < p := by positivity
  have hqs : q < s := by linarith
  have hpq : p < q := by
    rw [hSpanIdentity, rangePolynomial_2]
    apply div_lt_div_of_pos_left hs (by norm_num)
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ < 2 ^ (K + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hContDiffEqContDiffId : ∀ v : Space N, 0 ≤ detIdentity v := fun v => Finset.sum_nonneg fun i _ => by positivity
  have hF0 : ∀ z, 0 ≤ F z := fun z => div_nonneg (hContDiffEqContDiffId _) (hContDiffEqContDiffId _)
  have hG0Impl : ∀ ρ, 0 ≤ ρ → 0 ≤ G ρ := fun ρ hρ =>
    mul_nonneg hρ (intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun θ _ => hF0 _)
  have hCoeffMemSubring : ContinuousOn G (Icc 0 q) := continuousOnGtDetIdentity_4 hX h0 hqs
  have hAevalEqZero_7 : ContinuousOn G (Icc p q) := hCoeffMemSubring.mono (Icc_subset_Icc_left hp0.le)
  obtain ⟨ρ, hρ, hminImpl⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hpq.le)
    (continuousOn_id.mul hAevalEqZero_7)
  set m := ρ * G ρ with hm
  have kInProof : 0 < ρ := hp0.trans_le hρ.1
  have hLogEqS : ρ < s := hρ.2.trans_lt hqs
  have h1 : m * (K * Real.log 2) ≤ ∫ r in p..q, G r := by
    have hIntegralEqLog : ∫ r in p..q, r⁻¹ = K * Real.log 2 := by
      rw [integral_inv_of_pos hp0 hq0Impl, hSpanIdentity, rangePolynomial_2]
      rw [show s / 2 / (s / 2 ^ (K + 1)) = 2 ^ K by
        field_simp; ring]
      rw [Real.log_pow]
    rw [← hIntegralEqLog, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hpq.le
    · exact (continuousOn_const.mul (continuousOn_inv₀.mono fun x hx => (hp0.trans_le hx.1).ne')).intervalIntegrable_of_Icc hpq.le
    · exact hAevalEqZero_7.intervalIntegrable_of_Icc hpq.le
    · intro r hr
      have hr0 : 0 < r := hp0.trans_le hr.1
      have h := hminImpl hr
      change ρ * G ρ ≤ r * G r at h
      rw [← div_eq_mul_inv, div_le_iff₀ hr0]
      linarith
  have h2 : ∫ r in p..q, G r ≤ ∫ r in (0)..q, G r := by
    have haddImpl := intervalIntegral.integral_add_adjacent_intervals
      ((hCoeffMemSubring.mono (Icc_subset_Icc_right hpq.le)).intervalIntegrable_of_Icc (μ := volume) hp0.le)
      (hAevalEqZero_7.intervalIntegrable_of_Icc (μ := volume) hpq.le)
    have : 0 ≤ ∫ r in (0)..p, G r :=
      intervalIntegral.integral_nonneg hp0.le fun r hr => hG0Impl r hr.1
    linarith
  have h3 : ∫ r in (0)..q, G r ≤ E := detIdentityLeBall hX h0 hq0Impl.le hqs hint
  have hAlgebraMapBound_7 : m * (K * Real.log 2) ≤ E := h1.trans (h2.trans h3)
  have hm0 : 0 ≤ m := mul_nonneg kInProof.le (hG0Impl ρ kInProof.le)
  have hγ : ∀ θ, circleMap a ρ θ ∈ ball a s := fun θ => by
    rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos kInProof]
    exact hLogEqS
  have hDerivativeIdentity_3 : ContinuousOn (deriv X) (ball a s) := (hX.deriv isOpen_ball).continuousOn
  have hXc : ContinuousOn X (ball a s) := hX.continuousOn
  set ℓ := ∫ θ in (-π)..π, ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖ with contDiffAtInProof_19
  have hgcImpl : Continuous fun θ => ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖ := by
    have hc : Continuous (circleMap a ρ) := continuous_circleMap a ρ
    have hd : Continuous fun θ => deriv X (circleMap a ρ θ) :=
      hDerivativeIdentity_3.comp_continuous hc hγ
    have hx : Continuous fun θ => X (circleMap a ρ θ) := hXc.comp_continuous hc hγ
    exact (continuous_const.mul hd.norm).div hx.norm fun θ => norm_ne_zero_iff.2 (h0 _ (hγ θ))
  have hFc : Continuous fun θ => F (circleMap a ρ θ) :=
    (continuousOnGtDetIdentity_2 hX h0).comp_continuous (continuous_circleMap a ρ) hγ
  have hLe_53 : ℓ ^ 2 ≤ 2 * π * N * m := by
    refine (integralBound_33 hgcImpl).trans ?_
    have : ∫ θ in (-π)..π, (ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖) ^ 2 ≤
        ∫ θ in (-π)..π, N * ρ ^ 2 * F (circleMap a ρ θ) := by
      apply intervalIntegral.integral_mono_on (by linarith [pi_pos])
      · exact (hgcImpl.pow 2).intervalIntegrable _ _
      · exact (continuous_const.mul hFc).intervalIntegrable _ _
      · intro θ _
        set v := deriv X (circleMap a ρ θ)
        set x := X (circleMap a ρ θ)
        have hx : x ≠ 0 := h0 _ (hγ θ)
        have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
        have hxs : 0 < detIdentity x := valuePos_31 hx
        have h4 := normLeDetIdentity_2 v
        have h5 := detIdentityLeNorm_5 x
        simp only [hF]
        rw [div_pow, mul_pow, div_le_iff₀ (by positivity)]
        rw [show N * ρ ^ 2 * (detIdentity v / detIdentity x) * ‖x‖ ^ 2 = ρ ^ 2 * detIdentity v * ((N * ‖x‖ ^ 2) / detIdentity x) by
          field_simp]
        have h6Impl : 1 ≤ (N * ‖x‖ ^ 2) / detIdentity x := by rw [le_div_iff₀ hxs]; linarith
        have h7 : ρ ^ 2 * ‖v‖ ^ 2 ≤ ρ ^ 2 * detIdentity v := mul_le_mul_of_nonneg_left h4 (by positivity)
        have h8Impl := mul_nonneg (mul_nonneg (sq_nonneg ρ) (hContDiffEqContDiffId v)) (sub_nonneg.2 h6Impl)
        have h9Impl : ρ ^ 2 * detIdentity v * ((N * ‖x‖ ^ 2) / detIdentity x) =
            ρ ^ 2 * detIdentity v + ρ ^ 2 * detIdentity v * ((N * ‖x‖ ^ 2) / detIdentity x - 1) := by ring
        linarith
    calc 2 * π * ∫ θ in (-π)..π, (ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖) ^ 2
        ≤ 2 * π * ∫ θ in (-π)..π, N * ρ ^ 2 * F (circleMap a ρ θ) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 * π * N * m := by
          rw [intervalIntegral.integral_const_mul, hm, hG]; ring
  have hMulEqBy_230 : 2 * π * N * m ≤ 1 / 16 := by
    have hE0 : E ≤ L := hL
    have : m * (K * Real.log 2) ≤ L := hAlgebraMapBound_7.trans hE0
    have hLogEqBy_97 : 32 * π * N * L ≤ K * Real.log 2 := by
      rwa [div_le_iff₀ differentiableOnEqExp] at hKL
    have hKLeL : 0 < K * Real.log 2 := by positivity
    have : 32 * π * N * (m * (K * Real.log 2)) ≤ K * Real.log 2 := by
      calc 32 * π * N * (m * (K * Real.log 2)) ≤ 32 * π * N * L :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ ≤ K * Real.log 2 := hLogEqBy_97
    have : 32 * π * N * m ≤ 1 := by
      exact le_of_mul_le_mul_right (by linarith : (32 * π * N * m) * (K * Real.log 2) ≤ 1 * (K * Real.log 2)) hKLeL
    linarith
  have hValueNonneg_25 : 0 ≤ ℓ := intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun θ _ => by positivity
  have hℓ : ℓ ≤ 1 / 4 := by nlinarith
  have encardEuclideanGeometry := derivBound_5 hX h0 kInProof hLogEqS hℓ
  set A := ‖deriv X a‖
  set B := ‖X a‖
  have hB : 0 < B := norm_pos_iff.2 (h0 a ha)
  have hnum : detIdentity (deriv X a) ≤ N * A ^ 2 := detIdentityLeNorm_5 _
  have hden : B ^ 2 ≤ detIdentity (X a) := normLeDetIdentity_2 _
  have hAB : A ^ 2 * ρ ^ 2 ≤ 8 * π * N * m * B ^ 2 := by
    have h1 : (A * ρ) ^ 2 ≤ (2 * ℓ * B) ^ 2 := pow_le_pow_left₀ (by positivity) encardEuclideanGeometry 2
    have h2 : (2 * ℓ * B) ^ 2 = 4 * ℓ ^ 2 * B ^ 2 := by ring
    have h3 : 4 * ℓ ^ 2 * B ^ 2 ≤ 4 * (2 * π * N * m) * B ^ 2 := by gcongr
    nlinarith
  have hSStrictBound_2 : s ^ 2 ≤ 4 ^ (K + 1) * ρ ^ 2 := by
    have : s ≤ 2 ^ (K + 1) * ρ := by
      have := hρ.1; rw [hSpanIdentity, div_le_iff₀ (by positivity)] at this; linarith
    calc s ^ 2 ≤ (2 ^ (K + 1) * ρ) ^ 2 := pow_le_pow_left₀ hs.le this 2
      _ = 4 ^ (K + 1) * ρ ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm (K + 1) 2, pow_mul]; norm_num
  have infinitePlaceInProof_41 : detIdentity (deriv X a) / detIdentity (X a) ≤ N * A ^ 2 / B ^ 2 :=
    div_le_div₀ (by positivity) hnum (by positivity) hden
  have ht0Impl : 0 ≤ detIdentity (deriv X a) / detIdentity (X a) := div_nonneg (hContDiffEqContDiffId _) (hContDiffEqContDiffId _)
  have ht : detIdentity (deriv X a) / detIdentity (X a) * ρ ^ 2 ≤ 8 * π * N ^ 2 * m := by
    calc detIdentity (deriv X a) / detIdentity (X a) * ρ ^ 2 ≤ N * A ^ 2 / B ^ 2 * ρ ^ 2 :=
          mul_le_mul_of_nonneg_right infinitePlaceInProof_41 (by positivity)
      _ = N * (A ^ 2 * ρ ^ 2) / B ^ 2 := by ring
      _ ≤ N * (8 * π * N * m * B ^ 2) / B ^ 2 := by gcongr
      _ = 8 * π * N ^ 2 * m := by field_simp
  have hs2Impl : s ^ 2 * (detIdentity (deriv X a) / detIdentity (X a)) ≤ 4 ^ (K + 1) * (8 * π * N ^ 2 * m) := by
    calc s ^ 2 * (detIdentity (deriv X a) / detIdentity (X a)) ≤ 4 ^ (K + 1) * ρ ^ 2 * (detIdentity (deriv X a) / detIdentity (X a)) :=
          mul_le_mul_of_nonneg_right hSStrictBound_2 ht0Impl
      _ = 4 ^ (K + 1) * (detIdentity (deriv X a) / detIdentity (X a) * ρ ^ 2) := by ring
      _ ≤ 4 ^ (K + 1) * (8 * π * N ^ 2 * m) := by gcongr
  have hK0 : (0 : ℝ) < K * Real.log 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hK0]
  calc s ^ 2 * (detIdentity (deriv X a) / detIdentity (X a)) * (K * Real.log 2)
      ≤ 4 ^ (K + 1) * (8 * π * N ^ 2 * m) * (K * Real.log 2) :=
        mul_le_mul_of_nonneg_right hs2Impl hK0.le
    _ = 8 * π * N ^ 2 * 4 ^ (K + 1) * (m * (K * Real.log 2)) := by ring
    _ ≤ 8 * π * N ^ 2 * 4 ^ (K + 1) * E := by gcongr

end Arithmetic.Hyperbolic
