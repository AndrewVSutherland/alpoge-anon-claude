import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic.Hyperbolic

private lemma continuousGtCircleMap_2 : Continuous fun p : ℝ × ℝ => circleMap 0 p.1 p.2 := by
  unfold circleMap; fun_prop

private lemma circleMapMemClosedBall {r : ℝ} (θ : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    circleMap 0 r θ ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_nonneg hr.1]
  exact hr.2

private lemma ballEqIoo_2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℂ → E) : ∫ z in ball (0 : ℂ) 1, F z =
      ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, p.1 • F (circleMap 0 p.1 p.2) := by
  have hS : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := measurableSet_Ioo.prod MeasurableSet.univ
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm,
    polarCoord_target]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    (g := (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)).indicator (fun p => p.1 • F (circleMap 0 p.1 p.2)))]
  · have hsetImpl : (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) ∩ (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) =
        Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := by
      ext p
      simp only [mem_inter_iff, mem_prod, mem_Ioi, mem_Ioo, mem_univ, and_true]
      constructor
      · rintro ⟨⟨h1, h2⟩, -, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h1, h3⟩
    rw [setIntegral_indicator hS, hsetImpl]
  · rintro p ⟨hp1, -⟩
    have hsymm : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
      rw [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [hsymm]
    have hn : ‖circleMap 0 p.1 p.2‖ = p.1 := by
      rw [norm_circleMap_zero, abs_of_pos (mem_Ioi.mp hp1)]
    by_cases h : p.1 < 1
    · rw [indicator_of_mem (by simpa [mem_ball, hn] using h),
        indicator_of_mem (show p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) from ⟨⟨hp1, h⟩, mem_univ _⟩)]
    · rw [indicator_of_notMem (by simpa [mem_ball, hn] using h), smul_zero,
        indicator_of_notMem (fun hp => h hp.1.2)]

private lemma iooEqIntegral_2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (hf : IntegrableOn f (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi)) :
    ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, f p =
      ∫ r in (0 : ℝ)..1, ∫ θ in (-Real.pi)..Real.pi, f (r, θ) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [Measure.volume_eq_prod] at hf ⊢
  rw [setIntegral_prod f hf, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  rw [intervalIntegral.integral_of_le hpi, integral_Ioc_eq_integral_Ioo]

private lemma iooEqIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (hf : IntegrableOn f (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi)) :
    ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, f p =
      ∫ θ in (-Real.pi)..Real.pi, ∫ r in (0 : ℝ)..1, f (r, θ) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hf' : Integrable (f ∘ Prod.swap) ((volume.restrict (Ioo (-Real.pi) Real.pi)).prod
      (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hf
    exact hf.swap
  rw [Measure.prod_restrict] at hf'
  rw [Measure.volume_eq_prod, ← setIntegral_prod_swap, setIntegral_prod (fun z => f z.swap) hf',
    intervalIntegral.integral_of_le hpi, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rfl

private lemma integrableOnIoo {E : Type*} [NormedAddCommGroup E]
    {K : ℝ × ℝ → E} (hK : ContinuousOn K (Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi)) :
    IntegrableOn K (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
  exact (hK.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

private lemma integrableOnGtLog_7 {K : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K (Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi)) :
    IntegrableOn (fun p => Real.log p.1 * K p) (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have differentiableOnEqExp : Integrable (fun p : ℝ × ℝ => Real.log p.1)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    refine Integrable.comp_fst ?_ _
    have := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).1
    exact this.mono_set Ioo_subset_Ioc_self
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have := differentiableOnEqExp.bdd_mul (f := K) (c := C) ?_ ?_
  · simpa only [mul_comm] using this
  · rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hK.mono hsub).aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
  · rw [Measure.prod_restrict]
    exact ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      fun p hp => hC p (hsub hp)

private lemma circleAverageEqCircleMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) : Real.circleAverage f 0 1 =
      (2 * Real.pi)⁻¹ • ∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 1 θ) := by
  rw [Real.circleAverage_def]
  congr 1
  have h := ((periodic_circleMap 0 1).comp f).intervalIntegral_add_eq 0 (-Real.pi)
  simp only [Function.comp_def, zero_add] at h
  rw [h]
  congr 1
  ring

private lemma addIdentity_1011 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℂ →L[ℝ] ℂ →L[ℝ] F) {e : ℂ} (he : ‖e‖ = 1) :
    L e e + L (e * I) (e * I) = L 1 1 + L I I := by
  have hn : e.re ^ 2 + e.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq e
    rw [he, Complex.normSq_apply] at this
    nlinarith
  have h1 : e.re • (1 : ℂ) + e.im • I = e := by apply Complex.ext <;> simp
  have h2 : e.re • I - e.im • (1 : ℂ) = e * I := by apply Complex.ext <;> simp
  have key : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → L (a • (1 : ℂ) + b • I) (a • (1 : ℂ) + b • I) +
      L (a • I - b • (1 : ℂ)) (a • I - b • (1 : ℂ)) = L 1 1 + L I I := by
    intro a b hab
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply]
    calc _ = (a ^ 2 + b ^ 2) • (L 1 1 + L I I) := by module
      _ = _ := by rw [hab, one_smul]
  have := key e.re e.im hn
  rwa [h1, h2] at this

private lemma addIdentity_1245 (L : ℂ →L[ℝ] ℂ) {e : ℂ} (he : ‖e‖ = 1) :
    e * (L e + I * L (e * I)) = L 1 + I * L I := by
  have hn : (e.re : ℂ) ^ 2 + (e.im : ℂ) ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq e
    rw [he, Complex.normSq_apply] at this
    exact_mod_cast (by nlinarith : e.re ^ 2 + e.im ^ 2 = 1)
  have h1 : e.re • (1 : ℂ) + e.im • I = e := by apply Complex.ext <;> simp
  have h2 : e.re • I - e.im • (1 : ℂ) = e * I := by apply Complex.ext <;> simp
  have key : ∀ a b : ℝ, (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 → ((a : ℂ) + b * I) *
      (L (a • (1 : ℂ) + b • I) + I * L (a • I - b • (1 : ℂ))) = L 1 + I * L I := by
    intro a b hab
    simp only [map_add, map_sub, map_smul]
    simp only [Complex.real_smul]
    linear_combination (L 1 + I * L I) * hab + ((a : ℂ) * b * L I - (b : ℂ) ^ 2 * L 1) * Complex.I_sq
  have := key e.re e.im hn
  rwa [h1, h2, Complex.re_add_im] at this

private lemma continuousAtFderiv_2 {u : ℂ → ℝ} {z : ℂ} (h : ContDiffAt ℝ 2 u z) :
    ContinuousAt (fderiv ℝ u) z ∧ DifferentiableAt ℝ (fderiv ℝ u) z ∧
      ContinuousAt (fderiv ℝ (fderiv ℝ u)) z := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ u) z := h.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ u)) z := h1.fderiv_right (by norm_num)
  exact ⟨h1.continuousAt, h1.differentiableAt (by norm_num), h2.continuousAt⟩

section Jensen

variable {u : ℂ → ℝ}

private def fderivCircleMap (u : ℂ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ u (circleMap 0 p.1 p.2) (circleMap 0 1 p.2) +
    p.1 * fderiv ℝ (fderiv ℝ u) (circleMap 0 p.1 p.2) (circleMap 0 1 p.2) (circleMap 0 1 p.2)

private def fderivCircleMap_2 (u : ℂ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * fderiv ℝ (fderiv ℝ u) (circleMap 0 p.1 p.2) (circleMap 0 1 p.2 * I) (circleMap 0 1 p.2 * I) -
    fderiv ℝ u (circleMap 0 p.1 p.2) (circleMap 0 1 p.2)

private lemma hasDerivAtGtCircleMap (r θ : ℝ) :
    HasDerivAt (fun s : ℝ => circleMap 0 s θ) (circleMap 0 1 θ) r := by
  simpa [circleMap] using ((hasDerivAt_id r).ofReal_comp).mul_const (exp (θ * I))

private lemma continuousOnGtFderiv_8 (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) :
    ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ u (circleMap 0 p.1 p.2)) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ u) (circleMap 0 p.1 p.2))
        (Icc (0 : ℝ) 1 ×ˢ univ) := by
  have hreg : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), _ := fun p hp =>
    continuousAtFderiv_2 (hu _ (circleMapMemClosedBall p.2 hp.1))
  exact ⟨fun p hp => ((hreg p hp).1.comp (f := fun q : ℝ × ℝ => circleMap 0 q.1 q.2)
      continuousGtCircleMap_2.continuousAt).continuousWithinAt,
    fun p hp => ((hreg p hp).2.2.comp (f := fun q : ℝ × ℝ => circleMap 0 q.1 q.2)
      continuousGtCircleMap_2.continuousAt).continuousWithinAt⟩

private lemma logEqCircleMap (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z)
    (θ : ℝ) : ∫ r in (0 : ℝ)..1, -Real.log r * fderivCircleMap u (r, θ) =
      u (circleMap 0 1 θ) - u 0 := by
  obtain ⟨h1, h2⟩ := continuousOnGtFderiv_8 hu
  have logInProof_154 : ∀ r ∈ Icc (0 : ℝ) 1, ((r, θ) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    fun r hr => ⟨hr, mem_univ _⟩
  have hmapImpl : MapsTo (fun r : ℝ => ((r, θ) : ℝ × ℝ)) (Icc 0 1) (Icc (0 : ℝ) 1 ×ˢ univ) := logInProof_154
  have hD1 : ContinuousOn (fun r : ℝ => fderiv ℝ u (circleMap 0 r θ)) (Icc 0 1) :=
    h1.comp (Continuous.continuousOn (by fun_prop)) hmapImpl
  have hD2Impl : ContinuousOn (fun r : ℝ => fderiv ℝ (fderiv ℝ u) (circleMap 0 r θ)) (Icc 0 1) :=
    h2.comp (Continuous.continuousOn (by fun_prop)) hmapImpl
  have hu0 : ContinuousOn (fun r : ℝ => u (circleMap 0 r θ)) (Icc 0 1) := fun r hr =>
    ((hu _ (circleMapMemClosedBall θ hr)).continuousAt.comp (f := fun s : ℝ => circleMap 0 s θ)
      (continuousGtCircleMap_2.comp (by fun_prop : Continuous fun s : ℝ => (s, θ))).continuousAt).continuousWithinAt
  have hF : ContinuousOn (fun r : ℝ => -(r * Real.log r) * fderiv ℝ u (circleMap 0 r θ) (circleMap 0 1 θ) +
      u (circleMap 0 r θ)) (Icc 0 1) :=
    ((Real.continuous_mul_log.continuousOn.neg).mul (hD1.clm_apply continuousOn_const)).add hu0
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun r : ℝ => -(r * Real.log r) *
      fderiv ℝ u (circleMap 0 r θ) (circleMap 0 1 θ) + u (circleMap 0 r θ))
      (-Real.log r * fderivCircleMap u (r, θ)) r := by
    intro r hr
    have hz := hu _ (circleMapMemClosedBall θ (Ioo_subset_Icc_self hr))
    obtain ⟨-, hdiff, -⟩ := continuousAtFderiv_2 hz
    have hc := hasDerivAtGtCircleMap r θ
    have hA1 : HasDerivAt (fun s : ℝ => fderiv ℝ u (circleMap 0 s θ))
        (fderiv ℝ (fderiv ℝ u) (circleMap 0 r θ) (circleMap 0 1 θ)) r :=
      hdiff.hasFDerivAt.comp_hasDerivAt r hc
    have hA : HasDerivAt (fun s : ℝ => fderiv ℝ u (circleMap 0 s θ) (circleMap 0 1 θ))
        (fderiv ℝ (fderiv ℝ u) (circleMap 0 r θ) (circleMap 0 1 θ) (circleMap 0 1 θ)) r := by
      have := hA1.clm_apply (hasDerivAt_const r (circleMap 0 1 θ))
      rwa [map_zero, add_zero] at this
    have hB : HasDerivAt (fun s : ℝ => u (circleMap 0 s θ))
        (fderiv ℝ u (circleMap 0 r θ) (circleMap 0 1 θ)) r :=
      (hz.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r hc
    have hL := (Real.hasDerivAt_mul_log hr.1.ne').neg
    refine ((hL.mul hA).add hB).congr_deriv ?_
    unfold fderivCircleMap
    simp only [Pi.neg_apply]
    ring
  have hint : IntervalIntegrable (fun r => -Real.log r * fderivCircleMap u (r, θ)) volume 0 1 := by
    refine (intervalIntegral.intervalIntegrable_log'.neg).mul_continuousOn ?_
    rw [uIcc_of_le zero_le_one]
    unfold fderivCircleMap
    dsimp only
    exact (hD1.clm_apply continuousOn_const).add (continuousOn_id.mul
      ((hD2Impl.clm_apply continuousOn_const).clm_apply continuousOn_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF hderiv hint]
  simp [circleMap_zero_radius]

private lemma integralEqZero_7 (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∫ θ in (-Real.pi)..Real.pi, fderivCircleMap_2 u (r, θ) = 0 := by
  obtain ⟨h1, h2⟩ := continuousOnGtFderiv_8 hu
  have hmapImpl : MapsTo (fun θ : ℝ => ((r, θ) : ℝ × ℝ)) univ (Icc (0 : ℝ) 1 ×ˢ univ) :=
    fun θ _ => ⟨hr, mem_univ _⟩
  have hD1 : Continuous fun θ : ℝ => fderiv ℝ u (circleMap 0 r θ) :=
    continuousOn_univ.mp (h1.comp (Continuous.continuousOn (by fun_prop)) hmapImpl)
  have hD2Impl : Continuous fun θ : ℝ => fderiv ℝ (fderiv ℝ u) (circleMap 0 r θ) :=
    continuousOn_univ.mp (h2.comp (Continuous.continuousOn (by fun_prop)) hmapImpl)
  have hderiv : ∀ θ ∈ uIcc (-Real.pi) Real.pi, HasDerivAt
      (fun θ : ℝ => fderiv ℝ u (circleMap 0 r θ) (circleMap 0 1 θ * I)) (fderivCircleMap_2 u (r, θ)) θ := by
    intro θ _
    obtain ⟨-, hdiff, -⟩ := continuousAtFderiv_2 (hu _ (circleMapMemClosedBall θ hr))
    have h := (hdiff.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap 0 r θ)).clm_apply
      ((hasDerivAt_circleMap 0 1 θ).mul_const I)
    refine h.congr_deriv ?_
    have hCircleMapIdentity_2 : circleMap 0 r θ * I = r • (circleMap 0 1 θ * I) := by
      simp only [circleMap, zero_add, Complex.real_smul, Complex.ofReal_one, one_mul]; ring
    have hIooIdentity : circleMap 0 1 θ * I * I = -circleMap 0 1 θ := by
      rw [mul_assoc, I_mul_I, mul_neg_one]
    unfold fderivCircleMap_2
    simp only [Function.comp_apply, hCircleMapIdentity_2, hIooIdentity, map_smul, map_neg, smul_apply, smul_eq_mul]
    ring
  have hint : IntervalIntegrable (fun θ => fderivCircleMap_2 u (r, θ)) volume (-Real.pi) Real.pi := by
    refine Continuous.intervalIntegrable ?_ _ _
    unfold fderivCircleMap_2
    have hc : Continuous fun θ : ℝ => circleMap 0 1 θ := continuous_circleMap 0 1
    exact (continuous_const.mul (((hD2Impl.clm_apply (hc.mul continuous_const)).clm_apply
      (hc.mul continuous_const)))).sub (hD1.clm_apply hc)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hp : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have e1 := periodic_circleMap 0 r (-Real.pi)
  have e2 := periodic_circleMap 0 1 (-Real.pi)
  rw [hp] at e1 e2
  rw [e1, e2, sub_self]

private lemma circleAverageEqBall_2
    (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) :
    Real.circleAverage u 0 1 - u 0 =
      ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * fderivInProof u z 1 := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  obtain ⟨h1, h2⟩ := continuousOnGtFderiv_8 hu
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi ⊆ Icc (0 : ℝ) 1 ×ˢ univ :=
    prod_mono subset_rfl (subset_univ _)
  have hc : ContinuousOn (fun p : ℝ × ℝ => circleMap 0 1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi) :=
    ((continuous_circleMap 0 1).comp continuous_snd).continuousOn
  have hA : IntegrableOn (fun p => -(Real.log p.1 * fderivCircleMap u p))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) :=
    (integrableOnGtLog_7 (((h1.mono hsub).clm_apply hc).add (continuousOn_fst.mul
      (((h2.mono hsub).clm_apply hc).clm_apply hc)))).neg
  have hB : IntegrableOn (fun p => -(Real.log p.1 * fderivCircleMap_2 u p))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) :=
    (integrableOnGtLog_7 ((continuousOn_fst.mul (((h2.mono hsub).clm_apply
      (hc.mul continuousOn_const)).clm_apply (hc.mul continuousOn_const))).sub
      ((h1.mono hsub).clm_apply hc))).neg
  have hptImpl : EqOn (fun p : ℝ × ℝ => p.1 • (2 / Real.pi * -Real.log ‖circleMap 0 p.1 p.2‖ *
      fderivInProof u (circleMap 0 p.1 p.2) 1))
      (fun p => (2 * Real.pi)⁻¹ * (-(Real.log p.1 * fderivCircleMap u p) +
        -(Real.log p.1 * fderivCircleMap_2 u p))) (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
    rintro ⟨r, θ⟩ ⟨hr, -⟩
    have hn : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr.1]
    have key := addIdentity_1011 (fderiv ℝ (fderiv ℝ u) (circleMap 0 r θ))
      (e := circleMap 0 1 θ) (by rw [norm_circleMap_zero, abs_one])
    unfold fderivCircleMap fderivCircleMap_2 fderivInProof
    simp only [hn, smul_eq_mul, mul_one]
    linear_combination (r * Real.log r / (2 * Real.pi)) * key
  rw [ballEqIoo_2, setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hptImpl,
    integral_const_mul, integral_add hA hB, iooEqIntegral _ hA,
    iooEqIntegral_2 _ hB]
  have eA : (∫ θ in (-Real.pi)..Real.pi, ∫ r in (0 : ℝ)..1, -(Real.log r * fderivCircleMap u (r, θ))) =
      ∫ θ in (-Real.pi)..Real.pi, (u (circleMap 0 1 θ) - u 0) :=
    intervalIntegral.integral_congr fun θ _ => by
      simpa only [neg_mul] using logEqCircleMap hu θ
  have eB : (∫ r in (0 : ℝ)..1, ∫ θ in (-Real.pi)..Real.pi, -(Real.log r * fderivCircleMap_2 u (r, θ))) = 0 := by
    have h0 : EqOn (fun r : ℝ => ∫ θ in (-Real.pi)..Real.pi, -(Real.log r * fderivCircleMap_2 u (r, θ)))
        (fun _ => (0 : ℝ)) (uIcc 0 1) := fun r hr => by
      rw [uIcc_of_le zero_le_one] at hr
      simp only [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
        integralEqZero_7 hu hr, mul_zero, neg_zero]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have hcont : Continuous fun θ : ℝ => u (circleMap 0 1 θ) :=
    continuous_iff_continuousAt.mpr fun θ => (hu _ (circleMapMemClosedBall θ
      ⟨zero_le_one, le_rfl⟩)).continuousAt.comp (continuous_circleMap 0 1).continuousAt
  simp only at eA eB ⊢
  rw [eA, eB, add_zero, intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, circleAverageEqCircleMap,
    smul_eq_mul, smul_eq_mul]
  field_simp
  ring

end Jensen

section circleMapInProof_13

variable {g : ℂ → ℂ}

private def circleMapFderiv_2 (g : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  circleMap 0 1 p.2 * g (circleMap 0 p.1 p.2) +
    p.1 * circleMap 0 1 p.2 * fderiv ℝ g (circleMap 0 p.1 p.2) (circleMap 0 1 p.2)

private def circleMapFderiv (g : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  I * (circleMap 0 1 p.2 * I * g (circleMap 0 p.1 p.2) +
    circleMap 0 1 p.2 * fderiv ℝ g (circleMap 0 p.1 p.2) (circleMap 0 p.1 p.2 * I))

private lemma continuousOnGtCircleMap (hg : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 g z) :
    ContinuousOn (fun p : ℝ × ℝ => g (circleMap 0 p.1 p.2)) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ g (circleMap 0 p.1 p.2)) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  have hreg : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ContDiffAt ℝ 1 g (circleMap 0 p.1 p.2) :=
    fun p hp => hg _ (circleMapMemClosedBall p.2 hp.1)
  exact ⟨fun p hp => ((hreg p hp).continuousAt.comp (f := fun q : ℝ × ℝ => circleMap 0 q.1 q.2)
      continuousGtCircleMap_2.continuousAt).continuousWithinAt,
    fun p hp => (((hreg p hp).fderiv_right (m := 0) le_rfl).continuousAt.comp
      (f := fun q : ℝ × ℝ => circleMap 0 q.1 q.2) continuousGtCircleMap_2.continuousAt).continuousWithinAt⟩

private lemma integralEqCircleMap (hg : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 g z) (θ : ℝ) :
    ∫ r in (0 : ℝ)..1, circleMapFderiv_2 g (r, θ) = circleMap 0 1 θ * g (circleMap 0 1 θ) := by
  obtain ⟨h1, h2⟩ := continuousOnGtCircleMap hg
  have hmapImpl : MapsTo (fun r : ℝ => ((r, θ) : ℝ × ℝ)) (Icc 0 1) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    fun r hr => ⟨hr, mem_univ _⟩
  have hG : ContinuousOn (fun r : ℝ => g (circleMap 0 r θ)) (Icc 0 1) :=
    h1.comp (Continuous.continuousOn (by fun_prop)) hmapImpl
  have hD : ContinuousOn (fun r : ℝ => fderiv ℝ g (circleMap 0 r θ)) (Icc 0 1) :=
    h2.comp (Continuous.continuousOn (by fun_prop)) hmapImpl
  have hF : ContinuousOn (fun r : ℝ => (r : ℂ) * circleMap 0 1 θ * g (circleMap 0 r θ)) (Icc 0 1) :=
    ((Complex.continuous_ofReal.continuousOn).mul continuousOn_const).mul hG
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt
      (fun r : ℝ => (r : ℂ) * circleMap 0 1 θ * g (circleMap 0 r θ)) (circleMapFderiv_2 g (r, θ)) r := by
    intro r hr
    have hz := hg _ (circleMapMemClosedBall θ (Ioo_subset_Icc_self hr))
    have hB : HasDerivAt (fun s : ℝ => g (circleMap 0 s θ))
        (fderiv ℝ g (circleMap 0 r θ) (circleMap 0 1 θ)) r :=
      (hz.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r (hasDerivAtGtCircleMap r θ)
    have hA : HasDerivAt (fun s : ℝ => (s : ℂ) * circleMap 0 1 θ) (1 * circleMap 0 1 θ) r :=
      ((hasDerivAt_id r).ofReal_comp).mul_const _
    refine (hA.mul hB).congr_deriv ?_
    unfold circleMapFderiv_2
    ring
  have hint : IntervalIntegrable (fun r => circleMapFderiv_2 g (r, θ)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    unfold circleMapFderiv_2
    dsimp only
    exact (continuousOn_const.mul hG).add (((Complex.continuous_ofReal.continuousOn).mul
      continuousOn_const).mul (hD.clm_apply continuousOn_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF hderiv hint]
  simp

private lemma integralEqZero_10 (hg : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 g z)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∫ θ in (-Real.pi)..Real.pi, circleMapFderiv g (r, θ) = 0 := by
  obtain ⟨h1, h2⟩ := continuousOnGtCircleMap hg
  have hmapImpl : MapsTo (fun θ : ℝ => ((r, θ) : ℝ × ℝ)) univ (Icc (0 : ℝ) 1 ×ˢ univ) :=
    fun θ _ => ⟨hr, mem_univ _⟩
  have hG : Continuous fun θ : ℝ => g (circleMap 0 r θ) :=
    continuousOn_univ.mp (h1.comp (Continuous.continuousOn (by fun_prop)) hmapImpl)
  have hD : Continuous fun θ : ℝ => fderiv ℝ g (circleMap 0 r θ) :=
    continuousOn_univ.mp (h2.comp (Continuous.continuousOn (by fun_prop)) hmapImpl)
  have hderiv : ∀ θ ∈ uIcc (-Real.pi) Real.pi, HasDerivAt
      (fun θ : ℝ => circleMap 0 1 θ * g (circleMap 0 r θ))
      (circleMap 0 1 θ * I * g (circleMap 0 r θ) +
        circleMap 0 1 θ * fderiv ℝ g (circleMap 0 r θ) (circleMap 0 r θ * I)) θ := by
    intro θ _
    have hz := hg _ (circleMapMemClosedBall θ hr)
    exact (hasDerivAt_circleMap 0 1 θ).mul
      ((hz.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap 0 r θ))
  have hc : Continuous fun θ : ℝ => circleMap 0 1 θ := continuous_circleMap 0 1
  have hint : IntervalIntegrable (fun θ => circleMap 0 1 θ * I * g (circleMap 0 r θ) +
      circleMap 0 1 θ * fderiv ℝ g (circleMap 0 r θ) (circleMap 0 r θ * I)) volume
      (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable (((hc.mul continuous_const).mul hG).add
      (hc.mul (hD.clm_apply ((continuous_circleMap 0 r).mul continuous_const)))) _ _
  unfold circleMapFderiv
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hp : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have e1 := periodic_circleMap 0 r (-Real.pi)
  have e2 := periodic_circleMap 0 1 (-Real.pi)
  rw [hp] at e1 e2
  rw [e1, e2, sub_self, mul_zero]

private lemma ballEqCircleAverage
    (hg : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 g z) :
    ∫ z in ball (0 : ℂ) 1, fderivInProof_2 g z 1 = Real.pi * Real.circleAverage (fun z => g z * z) 0 1 := by
  obtain ⟨h1, h2⟩ := continuousOnGtCircleMap hg
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi ⊆ Icc (0 : ℝ) 1 ×ˢ univ :=
    prod_mono subset_rfl (subset_univ _)
  have hc : ContinuousOn (fun p : ℝ × ℝ => circleMap 0 1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi) :=
    ((continuous_circleMap 0 1).comp continuous_snd).continuousOn
  have hr : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ)) (Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi) :=
    (Complex.continuous_ofReal.comp continuous_fst).continuousOn
  have hA : IntegrableOn (circleMapFderiv_2 g) (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
    refine integrableOnIoo ?_
    unfold circleMapFderiv_2
    exact (hc.mul (h1.mono hsub)).add ((hr.mul hc).mul ((h2.mono hsub).clm_apply hc))
  have hB : IntegrableOn (circleMapFderiv g) (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
    refine integrableOnIoo ?_
    unfold circleMapFderiv
    exact continuousOn_const.mul (((hc.mul continuousOn_const).mul (h1.mono hsub)).add
      (hc.mul ((h2.mono hsub).clm_apply (continuousGtCircleMap_2.continuousOn.mul
        continuousOn_const))))
  have hptImpl : EqOn (fun p : ℝ × ℝ => p.1 • fderivInProof_2 g (circleMap 0 p.1 p.2) 1)
      (fun p => (1 / 2 : ℂ) * (circleMapFderiv_2 g p + circleMapFderiv g p))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
    rintro ⟨r, θ⟩ -
    have key := addIdentity_1245 (fderiv ℝ g (circleMap 0 r θ)) (e := circleMap 0 1 θ)
      (by rw [norm_circleMap_zero, abs_one])
    have hCircleMapIdentity_2 : circleMap 0 r θ * I = r • (circleMap 0 1 θ * I) := by
      simp only [circleMap, zero_add, Complex.real_smul, Complex.ofReal_one, one_mul]; ring
    unfold circleMapFderiv_2 circleMapFderiv fderivInProof_2
    dsimp only
    rw [hCircleMapIdentity_2, map_smul (fderiv ℝ g (circleMap 0 r θ)) r (circleMap 0 1 θ * I)]
    simp only [Complex.real_smul, smul_eq_mul, mul_one]
    linear_combination (-(r : ℂ) / 2) * key -
      (circleMap 0 1 θ * g (circleMap 0 r θ) / 2) * Complex.I_sq
  rw [ballEqIoo_2, setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hptImpl,
    integral_const_mul, integral_add hA hB, iooEqIntegral _ hA,
    iooEqIntegral_2 _ hB]
  have eA : (∫ θ in (-Real.pi)..Real.pi, ∫ r in (0 : ℝ)..1, circleMapFderiv_2 g (r, θ)) =
      ∫ θ in (-Real.pi)..Real.pi, g (circleMap 0 1 θ) * circleMap 0 1 θ :=
    intervalIntegral.integral_congr fun θ _ => by
      rw [integralEqCircleMap hg θ, mul_comm]
  have h0 : EqOn (fun r : ℝ => ∫ θ in (-Real.pi)..Real.pi, circleMapFderiv g (r, θ))
      (fun _ => (0 : ℂ)) (uIcc 0 1) := fun r hr => by
    rw [uIcc_of_le zero_le_one] at hr
    exact integralEqZero_10 hg hr
  rw [eA, intervalIntegral.integral_congr h0, intervalIntegral.integral_zero, add_zero,
    circleAverageEqCircleMap, Complex.real_smul]
  push_cast
  field_simp

end circleMapInProof_13

theorem arithmeticHyperbolic_7 : ClosedBallContDiffAtCondition :=
  ⟨fun _ hu => circleAverageEqBall_2 hu,
    fun _ hg => ballEqCircleAverage hg⟩

end Arithmetic.Hyperbolic
