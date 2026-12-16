module
public import Mathlib

@[expose] public section

namespace ZeroFreeHalfPlane

open MeasureTheory

theorem iocBound_3 {f de : ℝ → ℝ} {n β h H P s ϑ : ℝ} (rEqZero : ∀ μ, 0 ≤ f μ) (hfnImpl : ∀ μ, f μ ≤ n)
    (hfm : Measurable f) (hValueEqZero_42 : ∀ μ < β, f μ = 0) (hf1 : ∀ μ ∈ Set.Ioc h H, f μ = 1)
    (hde : MonotoneOn de (Set.Ioi 0)) (hMulNonneg_5 : ∀ μ ∈ Set.Ioc 0 H, 0 ≤ de μ ∧ de μ ≤ μ * f μ) (hβ : 0 < β)
    (hHBound_2 : β ≤ H) (hh : 0 < h) (logDiscr_6 : h ≤ H) (hP : 2 ≤ P) (algebraMapInProof_158 : 4 * H / P ≤ h) (hValuePos_4 : 0 ≤ ϑ)
    (hs : s = de (H / P) ∨ (s = 0 ∧ de (H / P) ≤ ϑ)) :
    (∫ μ in Set.Ioc 0 (H / P), de μ / μ) - 4 * n * h / P - ϑ * Real.log (H / β) ≤
      (∫ μ in Set.Ioc (4 * h / P) h, min (μ * f μ) s / μ) + (∫ μ in Set.Ioc h H, min μ s / μ) -
        s * Real.log P := by
  have hP0 : 0 < P := by linarith
  have hH0 : 0 < H := lt_of_lt_of_le hh logDiscr_6
  have hn0Impl : 0 ≤ n := (rEqZero 0).trans (hfnImpl 0)
  have hLogEqMulNonneg_6 : 0 ≤ ϑ * Real.log (H / β) := mul_nonneg hValuePos_4 (Real.log_nonneg ((one_le_div hβ).2 hHBound_2))
  set a := H / P with mvPowerSeriesSlice
  set b := 4 * h / P with hcposInProof_3
  have ha0 : 0 < a := div_pos hH0 hP0
  have hb0Impl : 0 < b := div_pos (by linarith) hP0
  have lamInProof_86 : 4 * a ≤ h := by
    have := algebraMapInProof_158
    rw [mul_div_assoc] at this
    exact this
  have integerInProof_19 : a ≤ h := by linarith
  have haHImpl : a ≤ H := le_trans integerInProof_19 logDiscr_6
  have modularGroup : 4 ≤ P := by
    have h1 := (div_le_iff₀ hP0).1 algebraMapInProof_158
    nlinarith [mul_le_mul_of_nonneg_right logDiscr_6 hP0.le]
  have tendstoInProof_16 : b ≤ h := by
    rw [hcposInProof_3, div_le_iff₀ hP0]
    nlinarith
  have hnb : 4 * n * h / P = n * b := by rw [hcposInProof_3]; ring
  have hMulIdentity_407 : ∀ μ, 0 < μ → μ ≤ H → 0 ≤ de μ ∧ de μ ≤ μ * f μ := fun μ h1 h2 => hMulNonneg_5 μ ⟨h1, h2⟩
  have hmono : ∀ μ ν, 0 < μ → μ ≤ ν → de μ ≤ de ν := fun μ ν h1 h2 =>
    hde (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 (h1.trans_le h2)) h2
  have hSizeIdentity_3 : ∀ μ, 0 < μ → μ ≤ H → de μ / μ ≤ n := by
    intro μ h1 h2
    rw [div_le_iff₀ h1]
    nlinarith [(hMulIdentity_407 μ h1 h2).2, hfnImpl μ]
  have aevalIdentityNonneg_3 : ∀ μ, 0 < μ → μ ≤ H → 0 ≤ de μ / μ := fun μ h1 h2 =>
    div_nonneg (hMulIdentity_407 μ h1 h2).1 h1.le
  have hs0 : 0 ≤ s := by
    rcases hs with h1 | h1
    · rw [h1]; exact (hMulIdentity_407 a ha0 haHImpl).1
    · rw [h1.1]
  have hIq : IntegrableOn (fun μ => de μ / μ) (Set.Ioc 0 H) := by
    refine Integrable.mono' (continuous_const : Continuous fun _ : ℝ => n).integrableOn_Ioc ?_ ?_
    · exact ((aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
        (hde.mono Set.Ioc_subset_Ioi_self)).div aemeasurable_id).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (aevalIdentityNonneg_3 μ hμ.1 hμ.2)]
      exact hSizeIdentity_3 μ hμ.1 hμ.2
  have hIntervalIntegrableIdentity_5 : ∀ u v, 0 ≤ u → u ≤ v → v ≤ H → IntervalIntegrable (fun μ => de μ / μ) volume u v :=
    fun u v hu huv hvImpl => (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).2
      (hIq.mono_set (Set.Ioc_subset_Ioc hu hvImpl))
  have hIm : IntegrableOn (fun μ => min (μ * f μ) s / μ) (Set.Ioc b h) := by
    refine Measure.integrableOn_of_bounded (M := n) measure_Ioc_lt_top.ne ?_ ?_
    · exact (((measurable_id.mul hfm).min measurable_const).div measurable_id).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
      have h0 : 0 < μ := hb0Impl.trans hμ.1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (le_min (mul_nonneg h0.le (rEqZero μ)) hs0) h0.le),
        div_le_iff₀ h0]
      nlinarith [min_le_left (μ * f μ) s, hfnImpl μ]
  have hMeasurableSetEqMeasurableSetIoo : ∀ u v, b ≤ u → u ≤ v → v ≤ h →
      IntervalIntegrable (fun μ => min (μ * f μ) s / μ) volume u v :=
    fun u v hu huv hvImpl => (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).2
      (hIm.mono_set (Set.Ioc_subset_Ioc hu hvImpl))
  have hIntervalIntegrableEqBy_3 : ∀ c u v : ℝ, 0 < u → u ≤ v → IntervalIntegrable (fun μ => c / μ) volume u v := by
    intro c u v hu huv
    refine ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id fun x hx => ?_)
    rw [Set.uIcc_of_le huv] at hx
    exact (hu.trans_le hx.1).ne'
  have hAevalEqAlgebraMap_3 : ∀ c u v : ℝ, 0 < u → u ≤ v → ∫ μ in u..v, c / μ = c * Real.log (v / u) := by
    intro c u v hu huv
    rw [show (fun μ : ℝ => c / μ) = fun μ => c * μ⁻¹ from funext fun μ => div_eq_mul_inv c μ,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hu (hu.trans_le huv)]
  rw [← intervalIntegral.integral_of_le ha0.le, ← intervalIntegral.integral_of_le tendstoInProof_16,
    ← intervalIntegral.integral_of_le logDiscr_6]
  rcases hs with hsB | ⟨hsZ, hIntegralMonoOnOfLeIoo⟩
  ·
    have hsμ : ∀ μ, a ≤ μ → μ ≤ H → s ≤ μ * f μ := fun μ h1 h2 => by
      rw [hsB]; exact (hmono a μ ha0 h1).trans (hMulIdentity_407 μ (ha0.trans_le h1) h2).2
    have h3 : ∫ μ in h..H, min μ s / μ = s * Real.log (H / h) := by
      rw [← hAevalEqAlgebraMap_3 s h H hh logDiscr_6]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun μ hμ => ?_)
      rw [Set.uIoc_of_le logDiscr_6] at hμ
      have h1 := hsμ μ (integerInProof_19.trans hμ.1.le) hμ.2
      rw [hf1 μ hμ, mul_one] at h1
      rw [min_eq_right h1]
    rcases le_or_gt b a with hba | hab
    · have matrixEqOne_60 := intervalIntegral.integral_add_adjacent_intervals
        (hIntervalIntegrableIdentity_5 0 b le_rfl hb0Impl.le (hba.trans haHImpl)) (hIntervalIntegrableIdentity_5 b a hb0Impl.le hba haHImpl)
      have submoduleIdentity_78 := intervalIntegral.integral_add_adjacent_intervals
        (hMeasurableSetEqMeasurableSetIoo b a le_rfl hba integerInProof_19) (hMeasurableSetEqMeasurableSetIoo a h hba integerInProof_19 le_rfl)
      have nLePow_10 : ∫ μ in (0 : ℝ)..b, de μ / μ ≤ ∫ μ in (0 : ℝ)..b, n :=
        intervalIntegral.integral_mono_on_of_le_Ioo hb0Impl.le (hIntervalIntegrableIdentity_5 0 b le_rfl hb0Impl.le (hba.trans haHImpl))
          intervalIntegrable_const fun μ hμ => hSizeIdentity_3 μ hμ.1 (hμ.2.le.trans (hba.trans haHImpl))
      have nLePow_6 : ∫ μ in b..a, de μ / μ ≤ ∫ μ in b..a, min (μ * f μ) s / μ :=
        intervalIntegral.integral_mono_on_of_le_Ioo hba (hIntervalIntegrableIdentity_5 b a hb0Impl.le hba haHImpl) (hMeasurableSetEqMeasurableSetIoo b a le_rfl hba integerInProof_19)
          fun μ hμ => by
            have h0 : 0 < μ := hb0Impl.trans hμ.1
            refine div_le_div_of_nonneg_right (le_min (hMulIdentity_407 μ h0 (hμ.2.le.trans haHImpl)).2 ?_) h0.le
            rw [hsB]; exact hmono μ a h0 hμ.2.le
      have addLeMul_20 : ∫ μ in a..h, s / μ ≤ ∫ μ in a..h, min (μ * f μ) s / μ :=
        intervalIntegral.integral_mono_on_of_le_Ioo integerInProof_19 (hIntervalIntegrableEqBy_3 s a h ha0 integerInProof_19) (hMeasurableSetEqMeasurableSetIoo a h hba integerInProof_19 le_rfl)
          fun μ hμ => div_le_div_of_nonneg_right
            (le_min (hsμ μ hμ.1.le (hμ.2.le.trans logDiscr_6)) le_rfl) (ha0.trans hμ.1).le
      have differentiableOnEqExp : Real.log (h / a) + Real.log (H / h) = Real.log P := by
        rw [← Real.log_mul (div_pos hh ha0).ne' (div_pos hH0 hh).ne']
        congr 1
        rw [mvPowerSeriesSlice]
        field_simp
      have hc : ∫ μ in (0 : ℝ)..b, n = b * n := by simp
      rw [hAevalEqAlgebraMap_3 s a h ha0 integerInProof_19] at addLeMul_20
      nlinarith [matrixEqOne_60, submoduleIdentity_78, nLePow_10, nLePow_6, addLeMul_20, h3, differentiableOnEqExp, hc, hnb, hLogEqMulNonneg_6]
    · have nLePow_10 : ∫ μ in (0 : ℝ)..a, de μ / μ ≤ ∫ μ in (0 : ℝ)..a, n :=
        intervalIntegral.integral_mono_on_of_le_Ioo ha0.le (hIntervalIntegrableIdentity_5 0 a le_rfl ha0.le haHImpl)
          intervalIntegrable_const fun μ hμ => hSizeIdentity_3 μ hμ.1 (hμ.2.le.trans haHImpl)
      have addLeMul_20 : ∫ μ in b..h, s / μ ≤ ∫ μ in b..h, min (μ * f μ) s / μ :=
        intervalIntegral.integral_mono_on_of_le_Ioo tendstoInProof_16 (hIntervalIntegrableEqBy_3 s b h hb0Impl tendstoInProof_16) (hMeasurableSetEqMeasurableSetIoo b h le_rfl tendstoInProof_16 le_rfl)
          fun μ hμ => div_le_div_of_nonneg_right
            (le_min (hsμ μ (hab.le.trans hμ.1.le) (hμ.2.le.trans logDiscr_6)) le_rfl) (hb0Impl.trans hμ.1).le
      rw [hAevalEqAlgebraMap_3 s b h hb0Impl tendstoInProof_16] at addLeMul_20
      have hc : ∫ μ in (0 : ℝ)..a, n = a * n := by simp
      have hMulEqBy_143 : s ≤ n * a := by
        rw [hsB]; nlinarith [(hMulIdentity_407 a ha0 haHImpl).2, hfnImpl a]
      have differentiableOnEqExp : Real.log (h / b) + Real.log (H / h) = Real.log P - Real.log (b / a) := by
        rw [← Real.log_mul (div_pos hh hb0Impl).ne' (div_pos hH0 hh).ne',
          ← Real.log_div hP0.ne' (div_pos hb0Impl ha0).ne']
        congr 1
        rw [mvPowerSeriesSlice, hcposInProof_3]
        field_simp
      have hlb : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha0).2 hab.le)
      have k1Impl : s * Real.log (b / a) ≤ (n * a) * Real.log (b / a) := mul_le_mul_of_nonneg_right hMulEqBy_143 hlb
      have k2Impl : (n * a) * Real.log (b / a) ≤ (n * a) * (b / a - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb0Impl ha0)) (mul_nonneg hn0Impl ha0.le)
      have k3 : (n * a) * (b / a - 1) = n * b - n * a := by field_simp
      have hslImpl : s * Real.log (h / b) + s * Real.log (H / h) = s * Real.log P - s * Real.log (b / a) := by
        rw [← mul_add, differentiableOnEqExp, mul_sub]
      nlinarith [nLePow_10, addLeMul_20, h3, hc, hnb, hLogEqMulNonneg_6, k1Impl, k2Impl, k3, hslImpl]
  ·
    have hR1 : 0 ≤ ∫ μ in b..h, min (μ * f μ) s / μ :=
      intervalIntegral.integral_nonneg tendstoInProof_16 fun μ hμ => by
        have h0 : 0 < μ := hb0Impl.trans_le hμ.1
        exact div_nonneg (le_min (mul_nonneg h0.le (rEqZero μ)) hs0) h0.le
    have hR2Impl : 0 ≤ ∫ μ in h..H, min μ s / μ :=
      intervalIntegral.integral_nonneg logDiscr_6 fun μ hμ => by
        have h0 : 0 < μ := hh.trans_le hμ.1
        exact div_nonneg (le_min h0.le hs0) h0.le
    have hzeroImpl : ∀ u, 0 ≤ u → u ≤ a → u ≤ β → ∫ μ in (0 : ℝ)..u, de μ / μ ≤ 0 := by
      intro u hu hua hIsUnitIdentity_7
      calc ∫ μ in (0 : ℝ)..u, de μ / μ ≤ ∫ μ in (0 : ℝ)..u, (0 : ℝ) :=
            intervalIntegral.integral_mono_on_of_le_Ioo hu (hIntervalIntegrableIdentity_5 0 u le_rfl hu (hua.trans haHImpl))
              intervalIntegrable_const fun μ hμ => by
                have h0 : 0 < μ := hμ.1
                have := (hMulIdentity_407 μ h0 (hμ.2.le.trans (hua.trans haHImpl))).2
                rw [hValueEqZero_42 μ (hμ.2.trans_le hIsUnitIdentity_7), mul_zero] at this
                exact div_nonpos_of_nonpos_of_nonneg this h0.le
        _ = 0 := by simp
    have hL : ∫ μ in (0 : ℝ)..a, de μ / μ ≤ ϑ * Real.log (H / β) := by
      rcases le_or_gt a β with hFinsuppDistinct | hABound_5
      · exact (hzeroImpl a ha0.le le_rfl hFinsuppDistinct).trans hLogEqMulNonneg_6
      · have split := intervalIntegral.integral_add_adjacent_intervals
          (hIntervalIntegrableIdentity_5 0 β le_rfl hβ.le (hABound_5.le.trans haHImpl)) (hIntervalIntegrableIdentity_5 β a hβ.le hABound_5.le haHImpl)
        have b2Impl : ∫ μ in β..a, de μ / μ ≤ ∫ μ in β..a, ϑ / μ :=
          intervalIntegral.integral_mono_on_of_le_Ioo hABound_5.le (hIntervalIntegrableIdentity_5 β a hβ.le hABound_5.le haHImpl)
            (hIntervalIntegrableEqBy_3 ϑ β a hβ hABound_5.le) fun μ hμ => div_le_div_of_nonneg_right
              ((hmono μ a (hβ.trans hμ.1) hμ.2.le).trans hIntegralMonoOnOfLeIoo) (hβ.trans hμ.1).le
        rw [hAevalEqAlgebraMap_3 ϑ β a hβ hABound_5.le] at b2Impl
        have differentiableOnEqExp : Real.log (a / β) ≤ Real.log (H / β) :=
          Real.log_le_log (div_pos ha0 hβ) (div_le_div_of_nonneg_right haHImpl hβ.le)
        nlinarith [hzeroImpl β hβ.le hABound_5.le le_rfl, split, b2Impl, mul_le_mul_of_nonneg_left differentiableOnEqExp hValuePos_4]
    have h4 : 0 ≤ 4 * n * h / P := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hn0Impl) hh.le) hP0.le
    rw [hsZ, zero_mul, sub_zero]
    rw [hsZ] at hR1 hR2Impl
    linarith

end ZeroFreeHalfPlane
