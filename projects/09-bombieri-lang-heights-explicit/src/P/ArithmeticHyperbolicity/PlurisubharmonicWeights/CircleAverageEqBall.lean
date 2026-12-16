import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal

namespace Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_7.CircleAverageEqCircleAverageZeroTheory

open Arithmetic.Hyperbolic

private lemma fderivIdentity_118 (f : ℂ → ℝ) (y : ℂ) (r : ℝ) : fderivInProof f y (r : ℂ) = r ^ 2 * fderivInProof f y 1 := by
  have h2 : I • (r : ℂ) = r • (I • (1 : ℂ)) := by simp [mul_comm]
  have h1 : (r : ℂ) = r • (1 : ℂ) := by simp
  unfold fderivInProof
  rw [h2, h1]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma continuousAtGtFderiv_3 {v : ℂ → ℝ} {w : ℂ} (hvImpl : ContDiffAt ℝ 2 v w) :
    ContinuousAt (fun x => fderivInProof v x 1) w := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ v) w := hvImpl.fderiv_right (by norm_num)
  have h0 : ContinuousAt (fderiv ℝ (fderiv ℝ v)) w :=
    (h1.fderiv_right (m := 0) (by norm_num)).continuousAt
  unfold fderivInProof
  fun_prop

private lemma measurableGtFderiv (v : ℂ → ℝ) : Measurable (fun x => fderivInProof v x 1) := by
  unfold fderivInProof
  have h := measurable_fderiv ℝ (fderiv ℝ v)
  have hc : Continuous (fun L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => (L 1 1 + L (I • 1) (I • 1)) / 4) := by fun_prop
  exact hc.measurable.comp h

theorem circleAverageEqBall (hL : SpaceContDiffAtCondition) (hG : ClosedBallContDiffAtCondition) {v : ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hvImpl : ∀ z ∈ closedBall c ρ, ContDiffAt ℝ 2 v z)
    (hBallMembership_4 : ∀ z ∈ closedBall c ρ, 0 ≤ fderivInProof v z 1) :
    0 ≤ Real.circleAverage v c ρ - v c ∧
    ENNReal.ofReal (Real.circleAverage v c ρ - v c) = ∫⁻ w in ball c ρ,
      ENNReal.ofReal (Real.log (ρ / ‖w - c‖)) * ENNReal.ofReal (2 / Real.pi * fderivInProof v w 1) := by
  set g : ℂ → ℂ := fun z => (ρ : ℂ) * z + c with hg
  set u : ℂ → ℝ := fun z => v (g z) with hu
  have hgmem : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ closedBall c ρ := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    rw [mem_closedBall, dist_eq_norm, hg]
    simp only [add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    nlinarith
  have hgd : ∀ z, HasDerivAt g (ρ : ℂ) z := fun z => by
    have := ((hasDerivAt_id z).const_mul (ρ : ℂ)).add_const c
    rw [mul_one] at this
    exact this
  have hgf : ∀ z, fderiv ℂ g z 1 = ρ := fun z => by
    rw [(hgd z).hasFDerivAt.fderiv]; simp
  have hga : ∀ z, AnalyticAt ℂ g z := fun z =>
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have hgcImpl : ContDiff ℝ 2 g := by
    have : ContDiff ℂ 2 g := (contDiff_const.mul contDiff_id).add contDiff_const
    exact this.restrict_scalars ℝ
  have hlu : ∀ z ∈ closedBall (0 : ℂ) 1, fderivInProof u z 1 = ρ ^ 2 * fderivInProof v (g z) 1 := by
    intro z hz
    have := hL.2.1 ℂ ℂ v g z 1 (hvImpl _ (hgmem z hz)) (hga z)
    rw [show u = v ∘ g from rfl, this, hgf, fderivIdentity_118]
  have huc : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z := fun z hz =>
    (hvImpl _ (hgmem z hz)).comp z hgcImpl.contDiffAt
  have hJImpl := hG.1 u huc
  have hca : Real.circleAverage u 0 1 = Real.circleAverage v c ρ :=
    (Real.circleAverage_eq_circleAverage_zero_one).symm
  have hu0 : u 0 = v c := by simp [hu, hg]
  rw [hca, hu0] at hJImpl
  set k : ℂ → ℝ := fun w => Real.log (ρ / ‖w - c‖) * (2 / Real.pi * fderivInProof v w 1) with hk
  have hLogNonneg : ∀ w ∈ closedBall c ρ, 0 ≤ Real.log (ρ / ‖w - c‖) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rcases eq_or_lt_of_le (norm_nonneg (w - c)) with h | h
    · rw [← h, div_zero, Real.log_zero]
    · exact Real.log_nonneg ((one_le_div h).2 hw)
  have hk0Impl : ∀ w ∈ ball c ρ, 0 ≤ k w := fun w hw =>
    mul_nonneg (hLogNonneg w (ball_subset_closedBall hw))
      (mul_nonneg (by positivity) (hBallMembership_4 w (ball_subset_closedBall hw)))
  have hmp := measurePreserving_add_left (volume : Measure ℂ) c
  have hembImpl : MeasurableEmbedding (fun x : ℂ => c + x) := (MeasurableEquiv.addLeft c).measurableEmbedding
  have hpre : (fun x : ℂ => c + x) ⁻¹' ball c ρ = ball 0 ρ := by
    ext x; simp [dist_eq_norm]
  have hkeyImpl : ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * fderivInProof u z 1 = ∫ w in ball c ρ, k w := by
    have h1 : ∀ z ∈ ball (0 : ℂ) 1,
        2 / Real.pi * (-Real.log ‖z‖) * fderivInProof u z 1 = ρ ^ 2 * k (c + ρ • z) := by
      intro z hz
      rw [hlu z (ball_subset_closedBall hz)]
      have hgzImpl : g z = c + ρ • z := by simp [hg, Complex.real_smul, add_comm]
      have hn : ‖c + ρ • z - c‖ = ρ * ‖z‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      simp only [hk, hn, hgzImpl]
      rw [div_mul_cancel_left₀ hρ.ne', Real.log_inv]
      ring
    rw [setIntegral_congr_fun measurableSet_ball h1, integral_const_mul,
      Measure.setIntegral_comp_smul_of_pos volume (fun x => k (c + x)) (ball 0 1) hρ,
      smul_unitBall_of_pos hρ, Complex.finrank_real_complex]
    have htrImpl : ∫ x in ball (0 : ℂ) ρ, k (c + x) = ∫ w in ball c ρ, k w := by
      rw [← hmp.setIntegral_preimage_emb hembImpl k (ball c ρ), hpre]
    rw [htrImpl, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [hkeyImpl] at hJImpl
  have hmeas : Measurable k := by
    apply Measurable.mul
    · exact Real.measurable_log.comp (measurable_const.div (measurable_norm.comp (measurable_id.sub measurable_const)))
    · exact measurable_const.mul (measurableGtFderiv v)
  obtain ⟨M, hM⟩ := (isCompact_closedBall c ρ).exists_bound_of_continuousOn
    (fun w hw => (continuousAtGtFderiv_3 (hvImpl w hw)).continuousWithinAt)
  have hIntegrableOnEqBy_2 : IntegrableOn k (ball c ρ) := by
    rw [← hmp.integrableOn_comp_preimage hembImpl, hpre]
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (by simp) (α := 1) (C := ρ * (2 / Real.pi * M))
      (by simp) ?_ (hmeas.comp hembImpl.measurable).aestronglyMeasurable
    refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx => ?_)
    have hx' : c + x ∈ closedBall c ρ := by
      rw [mem_ball, dist_zero_right] at hx; rw [mem_closedBall, dist_eq_norm]; simpa using hx.le
    have hlg := hLogNonneg _ hx'
    simp only [Function.comp, hk, add_sub_cancel_left, Real.rpow_neg_one] at hlg ⊢
    simp only [norm_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg hlg, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
    have hM' := hM _ hx'
    rw [Real.norm_eq_abs] at hM'
    have hM0Impl : 0 ≤ M := (abs_nonneg _).trans hM'
    rcases eq_or_lt_of_le (norm_nonneg x) with h | h
    · rw [← h, div_zero, Real.log_zero]; simp
    · have hl : Real.log (ρ / ‖x‖) ≤ ρ * ‖x‖⁻¹ := by
        have := Real.log_le_sub_one_of_pos (div_pos hρ h)
        rw [div_eq_mul_inv] at this ⊢; linarith
      calc Real.log (ρ / ‖x‖) * (2 / Real.pi * |fderivInProof v (c + x) 1|)
          ≤ ρ * ‖x‖⁻¹ * (2 / Real.pi * M) := by
            apply mul_le_mul hl (mul_le_mul_of_nonneg_left hM' (by positivity)) (by positivity)
              (by positivity)
        _ = ρ * (2 / Real.pi * M) * ‖x‖⁻¹ := by ring
  have hnn : 0 ≤ᵐ[volume.restrict (ball c ρ)] k :=
    (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall hk0Impl)
  refine ⟨hJImpl ▸ setIntegral_nonneg measurableSet_ball hk0Impl, ?_⟩
  rw [hJImpl, ofReal_integral_eq_lintegral_ofReal hIntegrableOnEqBy_2 hnn]
  refine setLIntegral_congr_fun measurableSet_ball (fun w hw => ?_)
  exact ENNReal.ofReal_mul (hLogNonneg w (ball_subset_closedBall hw))

end Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_7.CircleAverageEqCircleAverageZeroTheory
