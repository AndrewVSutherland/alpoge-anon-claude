import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped Convolution ENNReal

namespace Arithmetic.Hyperbolic.AeConvolutionTendstoRightOfLocallyTheory

variable {n : ℕ}

private theorem powIdentity_900 (x : ℝ≥0∞) : x ^ (2 : ℝ) = x ^ 2 := by
  rw [← ENNReal.rpow_natCast]; norm_num

private theorem integralBound_22 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w h : α → ℝ≥0∞} (hw : AEMeasurable w μ) (hh : AEMeasurable h μ) (h1 : ∫⁻ a, w a ∂μ = 1) :
    (∫⁻ a, w a * h a ∂μ) ^ 2 ≤ ∫⁻ a, w a * h a ^ 2 ∂μ := by
  have hptImpl : ∀ a, w a * h a = w a ^ (1 / 2 : ℝ) * (w a * h a ^ 2) ^ (1 / 2 : ℝ) := by
    intro a
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc,
      ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), ← powIdentity_900,
      ← ENNReal.rpow_mul]
    norm_num
  have key := ENNReal.lintegral_mul_norm_pow_le hw (hw.mul (hh.pow_const 2)) (p := 1 / 2) (q := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [h1, ENNReal.one_rpow, one_mul] at key
  calc (∫⁻ a, w a * h a ∂μ) ^ 2 = (∫⁻ a, w a ^ (1 / 2 : ℝ) * (w a * h a ^ 2) ^ (1 / 2 : ℝ) ∂μ) ^ 2 := by
        simp_rw [← hptImpl]
    _ ≤ ((∫⁻ a, w a * h a ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
        simpa only [Pi.mul_apply] using key
    _ = ∫⁻ a, w a * h a ^ 2 ∂μ := by
        rw [← powIdentity_900, ← ENNReal.rpow_mul]; norm_num

private theorem lsmulLeIntegral {ρ : Space n → ℝ} (kInProof : ∀ t, 0 ≤ ρ t)
    (integrableInProof_22 : Integrable ρ) (algebraMapInProof_148 : ∫ t, ρ t = 1) {f : Space n → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    ∫⁻ y, ‖(ρ ⋆[lsmul ℝ ℝ, volume] f) y‖ₑ ^ 2 ≤ ∫⁻ y, ‖f y‖ₑ ^ 2 := by
  have hw1 : ∫⁻ t, ENNReal.ofReal (ρ t) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal integrableInProof_22 (Eventually.of_forall kInProof), algebraMapInProof_148,
      ENNReal.ofReal_one]
  have hwmImpl : AEMeasurable (fun t => ENNReal.ofReal (ρ t)) volume := integrableInProof_22.aemeasurable.ennreal_ofReal
  have hprodImpl : AEStronglyMeasurable (fun p : Space n × Space n => (lsmul ℝ ℝ) ((fun _ => (1 : ℝ)) p.2) (f (p.1 - p.2)))
      (volume.prod volume) :=
    aestronglyMeasurable_const.convolution_integrand (lsmul ℝ ℝ) hf
  have hH : AEMeasurable (Function.uncurry fun y t => ENNReal.ofReal (ρ t) * ‖f (y - t)‖ₑ ^ 2)
      (volume.prod volume) := by
    have h1 : AEMeasurable (fun p : Space n × Space n => ENNReal.ofReal (ρ p.2))
        (volume.prod volume) := hwmImpl.comp_snd
    have h2 : AEMeasurable (fun p : Space n × Space n => ‖f (p.1 - p.2)‖ₑ ^ 2)
        (volume.prod volume) := by simpa using hprodImpl.enorm.pow_const 2
    exact h1.mul h2
  calc ∫⁻ y, ‖(ρ ⋆[lsmul ℝ ℝ, volume] f) y‖ₑ ^ 2
      ≤ ∫⁻ y, ∫⁻ t, ENNReal.ofReal (ρ t) * ‖f (y - t)‖ₑ ^ 2 := by
        refine lintegral_mono fun y => ?_
        have hb : ‖(ρ ⋆[lsmul ℝ ℝ, volume] f) y‖ₑ ≤ ∫⁻ t, ENNReal.ofReal (ρ t) * ‖f (y - t)‖ₑ := by
          rw [convolution_def]
          refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun t => ?_))
          rw [lsmul_apply, enorm_smul, Real.enorm_eq_ofReal (kInProof t)]
        have hfy : AEMeasurable (fun t => ‖f (y - t)‖ₑ) volume :=
          (hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left_of_right_invariant volume y)).enorm
        exact le_trans (pow_le_pow_left₀ (by positivity) hb 2) (integralBound_22 hwmImpl hfy hw1)
    _ = ∫⁻ t, ∫⁻ y, ENNReal.ofReal (ρ t) * ‖f (y - t)‖ₑ ^ 2 := lintegral_lintegral_swap hH
    _ = ∫⁻ t, ENNReal.ofReal (ρ t) * ∫⁻ y, ‖f y‖ₑ ^ 2 := by
        refine lintegral_congr fun t => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_sub_right_eq_self (fun y => ‖f y‖ₑ ^ 2) t]
    _ = ∫⁻ y, ‖f y‖ₑ ^ 2 := by rw [lintegral_mul_const'' _ hwmImpl, hw1, one_mul]

private theorem eLpNormEqIntegral {g : Space n → ℂ} (hg : AEStronglyMeasurable g volume) :
    eLpNorm g 2 volume = (∫⁻ y, ‖g y‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg]
  simp

private theorem continuousNormed (φ : ContDiffBump (0 : Space n)) {f : Space n → ℂ}
    (hf : MemLp f 2) : Continuous (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) :=
  φ.hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ) φ.continuous_normed
    (hf.locallyIntegrable one_le_two)

theorem eLpNormBound (φ : ContDiffBump (0 : Space n)) {f : Space n → ℂ} (hf : MemLp f 2) :
    eLpNorm (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) 2 volume ≤ eLpNorm f 2 volume := by
  rw [eLpNormEqIntegral (continuousNormed φ hf).aestronglyMeasurable,
    eLpNormEqIntegral hf.aestronglyMeasurable]
  exact ENNReal.rpow_le_rpow (lsmulLeIntegral (ρ := φ.normed volume)
    (fun t => φ.nonneg_normed t) φ.integrable_normed φ.integral_normed hf.aestronglyMeasurable)
    (by norm_num)

theorem memLpNormed (φ : ContDiffBump (0 : Space n)) {f : Space n → ℂ} (hf : MemLp f 2) :
    MemLp (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) 2 := by
  have hlt : eLpNorm (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) 2 volume < ⊤ :=
    (eLpNormBound φ hf).trans_lt hf.eLpNorm_lt_top
  exact hlt

private theorem normIdentity_103 (a b : ℂ) :
    ‖a - b‖ₑ ^ 2 + ‖a + b‖ₑ ^ 2 = 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
  have h := parallelogram_law_with_norm ℝ a b
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  nlinarith [h]

theorem tendstoGtELpNorm {φ : ℕ → ContDiffBump (0 : Space n)} {K : ℝ}
    (hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0)) (h'φ : ∀ k, (φ k).rOut ≤ K * (φ k).rIn)
    {f : Space n → ℂ} (hf : MemLp f 2) :
    Tendsto (fun k => eLpNorm ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f - f) 2 volume) atTop
      (𝓝 0) := by
  set a : ℕ → Space n → ℂ := fun k => (φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hae : ∀ᵐ y, Tendsto (fun k => a k y) atTop (𝓝 (f y)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ (Eventually.of_forall h'φ)
      (hf.locallyIntegrable one_le_two)
  have hfsImpl : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  have hasImpl : ∀ k, AEStronglyMeasurable (a k) volume := fun k =>
    (continuousNormed (φ k) hf).aestronglyMeasurable
  set A := ∫⁻ y, ‖f y‖ₑ ^ 2 with hAEqAdd
  have hA : A ≠ ⊤ := by
    have h := hf.eLpNorm_lt_top
    rw [eLpNormEqIntegral hfsImpl] at h
    have h2 : ∀ x : ℝ≥0∞, x = (x ^ (1 / 2 : ℝ)) ^ 2 := fun x => by
      rw [← powIdentity_900, ← ENNReal.rpow_mul]; norm_num
    rw [h2 A]
    exact ENNReal.pow_ne_top h.ne
  have hCoefEqSumNonneg : ∀ k, ∫⁻ y, ‖a k y‖ₑ ^ 2 ≤ A := fun k =>
    lsmulLeIntegral (ρ := (φ k).normed volume) (fun t => (φ k).nonneg_normed t)
      (φ k).integrable_normed (φ k).integral_normed hfsImpl
  have hparImpl : ∀ k, (∫⁻ y, ‖a k y - f y‖ₑ ^ 2) + ∫⁻ y, ‖a k y + f y‖ₑ ^ 2 ≤ 4 * A := by
    intro k
    have hm : AEMeasurable (fun y => ‖a k y - f y‖ₑ ^ 2) volume :=
      ((hasImpl k).sub hfsImpl).enorm.pow_const 2
    rw [← lintegral_add_left' hm]
    calc ∫⁻ y, (‖a k y - f y‖ₑ ^ 2 + ‖a k y + f y‖ₑ ^ 2)
        = ∫⁻ y, (2 * ‖a k y‖ₑ ^ 2 + 2 * ‖f y‖ₑ ^ 2) :=
          lintegral_congr fun y => normIdentity_103 (a k y) (f y)
      _ = 2 * (∫⁻ y, ‖a k y‖ₑ ^ 2) + 2 * A := by
          rw [lintegral_add_left' (((hasImpl k).enorm.pow_const 2).const_mul 2),
            lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
      _ ≤ 2 * A + 2 * A := by gcongr; exact hCoefEqSumNonneg k
      _ = 4 * A := by ring
  have hENNRealEqBy : 4 * A ≤ liminf (fun k => ∫⁻ y, ‖a k y + f y‖ₑ ^ 2) atTop := by
    calc 4 * A = ∫⁻ y, liminf (fun k => ‖a k y + f y‖ₑ ^ 2) atTop := by
          rw [hAEqAdd, ← lintegral_const_mul' _ _ (by norm_num)]
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with y hy
          have ht : Tendsto (fun k => ‖a k y + f y‖ₑ ^ 2) atTop (𝓝 (‖f y + f y‖ₑ ^ 2)) :=
            ((ENNReal.continuous_pow 2).tendsto _).comp
              ((continuous_enorm.tendsto _).comp (hy.add tendsto_const_nhds))
          rw [ht.liminf_eq, ← two_mul, enorm_mul]
          have : ‖(2 : ℂ)‖ₑ = 2 := by rw [← ofReal_norm]; norm_num
          rw [this, mul_pow]; norm_num
      _ ≤ _ := lintegral_liminf_le' fun k => ((hasImpl k).add hfsImpl).enorm.pow_const 2
  have hX : Tendsto (fun k => ∫⁻ y, ‖a k y - f y‖ₑ ^ 2) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have h4 : 4 * A ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hA
    rcases eq_or_ne A 0 with hA0Impl | hA0Impl
    · refine Eventually.of_forall fun k => ?_
      have h := hparImpl k
      rw [hA0Impl, mul_zero] at h
      exact (le_self_add.trans h).trans (by positivity)
    have hlt : 4 * A - ε < liminf (fun k => ∫⁻ y, ‖a k y + f y‖ₑ ^ 2) atTop :=
      lt_of_lt_of_le (ENNReal.sub_lt_self h4 (by simp [hA0Impl]) hε.ne') hENNRealEqBy
    filter_upwards [eventually_lt_of_lt_liminf hlt] with k hk
    have hY : ∫⁻ y, ‖a k y + f y‖ₑ ^ 2 ≠ ⊤ := ne_top_of_le_ne_top h4 (le_add_self.trans (hparImpl k))
    have h1 : 4 * A ≤ ε + ∫⁻ y, ‖a k y + f y‖ₑ ^ 2 := by
      rw [add_comm]; exact tsub_le_iff_right.mp hk.le
    exact (ENNReal.add_le_add_iff_right hY).mp ((hparImpl k).trans h1)
  have heq : ∀ k, eLpNorm (a k - f) 2 volume = (∫⁻ y, ‖a k y - f y‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
    fun k => eLpNormEqIntegral ((hasImpl k).sub hfsImpl)
  refine (tendsto_congr heq).mpr ?_
  have := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hX
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this

end Arithmetic.Hyperbolic.AeConvolutionTendstoRightOfLocallyTheory
