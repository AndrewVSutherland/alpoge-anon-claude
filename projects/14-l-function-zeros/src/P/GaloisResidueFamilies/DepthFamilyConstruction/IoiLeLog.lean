module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.MemComplSingletonIffSetIntegralTheory

private theorem integrableOnGtIoi_4 {u v : ℝ → ℝ≥0} (hu : Measurable u) (hvImpl : Measurable v)
    (hu1 : ∀ μ, u μ ≤ 1) (hv1 : ∀ μ, v μ ≤ 1) {β₁ β₂ : ℝ} (hβ : 0 < β₁) (hβ' : β₁ ≤ β₂)
    (hus : ∀ μ, u μ ≠ 0 → μ ∈ Set.Ioc β₁ β₂) :
    IntegrableOn (fun μ : ℝ => (u μ : ℝ) * v μ / μ) (Set.Ioi 0) := by
  have hw : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc β₁ β₂) :=
    ((continuousOn_inv₀.mono fun x hx =>
      Set.mem_compl_singleton_iff.2 (ne_of_gt (lt_of_lt_of_le hβ hx.1)) :
        ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc β₁ β₂)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hW : IntegrableOn ((Set.Ioc β₁ β₂).indicator fun μ : ℝ => μ⁻¹) (Set.Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 hw).integrableOn
  refine hW.mono' ((hu.coe_nnreal_real.mul hvImpl.coe_nnreal_real).div measurable_id).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_))
  have hμ0 : 0 < μ := hμ
  have hMulIdentity_392 : 0 ≤ (u μ : ℝ) * v μ := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hMulIdentity_392 hμ0.le)]
  by_cases hm : μ ∈ Set.Ioc β₁ β₂
  · rw [Set.indicator_of_mem hm, ← one_div]
    exact div_le_div_of_nonneg_right (mul_le_one₀ (by exact_mod_cast hu1 μ) (v μ).2
      (by exact_mod_cast hv1 μ)) hμ0.le
  · have h0 : u μ = 0 := by
      by_contra h; exact hm (hus μ h)
    rw [Set.indicator_of_notMem hm, h0]
    simp

theorem ioiLeLog_3 {f h : ℝ → ℝ≥0} (hf : Measurable f) (hh : Measurable h) (hf1 : ∀ μ, f μ ≤ 1)
    (hh1Impl : ∀ μ, h μ ≤ 1) {β₁ β₂ δ : ℝ} (hβ : 0 < β₁) (hβ' : β₁ ≤ β₂)
    (hfsImpl : ∀ μ, f μ ≠ 0 → μ ∈ Set.Ioc β₁ β₂) (hhs : ∀ μ, h μ ≠ 0 → μ ∈ Set.Ioc β₁ β₂)
    (hd : ∀ μ, |(f μ : ℝ) - h μ| ≤ δ) :
    (∫ μ in Set.Ioi (0 : ℝ), (f μ : ℝ) * f μ / μ) + (∫ μ in Set.Ioi (0 : ℝ), (h μ : ℝ) * h μ / μ) -
      2 * ∫ μ in Set.Ioi (0 : ℝ), (f μ : ℝ) * h μ / μ ≤ δ ^ 2 * Real.log (β₂ / β₁) := by
  have hBBound_7 : 0 < β₂ := lt_of_lt_of_le hβ hβ'
  have i1Impl := integrableOnGtIoi_4 hf hf hf1 hf1 hβ hβ' hfsImpl
  have i2Impl := integrableOnGtIoi_4 hh hh hh1Impl hh1Impl hβ hβ' hhs
  have i3Impl := integrableOnGtIoi_4 hf hh hf1 hh1Impl hβ hβ' hfsImpl
  have hw : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc β₁ β₂) :=
    ((continuousOn_inv₀.mono fun x hx =>
      Set.mem_compl_singleton_iff.2 (ne_of_gt (lt_of_lt_of_le hβ hx.1)) :
        ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc β₁ β₂)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hW : IntegrableOn ((Set.Ioc β₁ β₂).indicator fun μ : ℝ => μ⁻¹) (Set.Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 hw).integrableOn
  have oneBound_20 : IntegrableOn (fun μ : ℝ => (f μ : ℝ) * f μ / μ + (h μ : ℝ) * h μ / μ) (Set.Ioi 0) := i1Impl.add i2Impl
  have hIntegrableOnEqConstMul : IntegrableOn (fun μ : ℝ => 2 * ((f μ : ℝ) * h μ / μ)) (Set.Ioi 0) := i3Impl.const_mul 2
  rw [← integral_const_mul, ← integral_add i1Impl i2Impl, ← integral_sub oneBound_20 hIntegrableOnEqConstMul]
  calc ∫ μ in Set.Ioi (0 : ℝ), ((f μ : ℝ) * f μ / μ + (h μ : ℝ) * h μ / μ - 2 * ((f μ : ℝ) * h μ / μ))
      ≤ ∫ μ in Set.Ioi (0 : ℝ), δ ^ 2 * (Set.Ioc β₁ β₂).indicator (fun μ : ℝ => μ⁻¹) μ := by
        refine setIntegral_mono_on (oneBound_20.sub hIntegrableOnEqConstMul) (hW.const_mul _) measurableSet_Ioi
          fun μ hμ => ?_
        have hμ0 : (0 : ℝ) < μ := hμ
        have he : (f μ : ℝ) * f μ / μ + (h μ : ℝ) * h μ / μ - 2 * ((f μ : ℝ) * h μ / μ) =
            ((f μ : ℝ) - h μ) ^ 2 / μ := by ring
        rw [he]
        by_cases hm : μ ∈ Set.Ioc β₁ β₂
        · rw [Set.indicator_of_mem hm, ← div_eq_mul_inv]
          refine div_le_div_of_nonneg_right ?_ hμ0.le
          have := hd μ
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
        · have h0 : f μ = 0 := by by_contra h'; exact hm (hfsImpl μ h')
          have h0Impl : h μ = 0 := by by_contra h'; exact hm (hhs μ h')
          rw [Set.indicator_of_notMem hm, h0, h0Impl]
          simp
    _ = δ ^ 2 * Real.log (β₂ / β₁) := by
        rw [integral_const_mul, setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.2 (show Set.Ioc β₁ β₂ ⊆ Set.Ioi 0 from fun x hx => lt_trans hβ hx.1), ← intervalIntegral.integral_of_le hβ',
          integral_inv_of_pos hβ hBBound_7]

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.MemComplSingletonIffSetIntegralTheory
