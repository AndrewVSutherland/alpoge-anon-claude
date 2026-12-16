import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ArithmeticHyperbolic

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.ApplyContinuousLinearMapContinuousTheory
open Arithmetic.Hyperbolic.BddAboveRangeOfHasCompactSupportTheory
variable {n : ℕ}

private theorem integrableOnIndicator_2 {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω) {u : Space n → ℂ}
    (hu : LocallyIntegrableOn u Ω) {K : Set (Space n)} (hK : IsCompact K) (hKInclusion_2 : K ⊆ Ω) :
    IntegrableOn (Ω.indicator u) K := by
  rw [IntegrableOn, integrable_indicator_iff mvPowerSeriesPderiv.measurableSet, IntegrableOn,
    Measure.restrict_restrict mvPowerSeriesPderiv.measurableSet, inter_eq_right.2 hKInclusion_2]
  exact hu.integrableOn_compact_subset hKInclusion_2 hK

private theorem aEStronglyMeasurableIndicator {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω) {u : Space n → ℂ}
    (hu : LocallyIntegrableOn u Ω) : AEStronglyMeasurable (Ω.indicator u) volume :=
  (aestronglyMeasurable_indicator_iff mvPowerSeriesPderiv.measurableSet).2 hu.aestronglyMeasurable

theorem integrableGtIndicator_3 {ρ : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) {Ω : Set (Space n)}
    (mvPowerSeriesPderiv : IsOpen Ω) {u : Space n → ℂ} (hu : LocallyIntegrableOn u Ω) {s : ℝ} (hs : 0 < s) {y : Space n}
    (hy : closedBall y s ⊆ Ω) : Integrable fun x => arithmeticHyperbolic_12 ρ s y x • Ω.indicator u x := by
  have hK := (integrableOnIndicator_2 mvPowerSeriesPderiv hu (isCompact_closedBall y s) hy).continuousOn_smul
    ((continuousGt_11 hρ s).comp (Continuous.prodMk_right y)).continuousOn (isCompact_closedBall y s)
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 hK
  intro x hx
  by_contra hxb
  rw [mem_closedBall, not_le] at hxb
  exact hx (by simp [valueEqZero_416 hρ hs hxb.le])

theorem indicatorIdentity_14 {ρ : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) {Ω : Set (Space n)}
    (mvPowerSeriesPderiv : IsOpen Ω) {u : Space n → ℂ} (hu : LocallyIntegrableOn u Ω) {s : ℝ} (hs : 0 < s)
    {φ : Space n → ℝ} (hφ : Continuous φ) (hasCompactSupportInProof_6 : HasCompactSupport φ) (cthickeningTsupport : cthickening s (tsupport φ) ⊆ Ω) :
    ∫ z, φ z • arithmeticHyperbolic_10 ρ s (Ω.indicator u) z =
      ∫ x, (∫ z, φ z * arithmeticHyperbolic_12 ρ s z x) • Ω.indicator u x := by
  set K := tsupport φ
  set L := cthickening s K
  have hL : IsCompact L := hasCompactSupportInProof_6.isCompact.cthickening
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hasCompactSupportInProof_6
  obtain ⟨C, hC⟩ := cBound_18 hρ s
  have hg : Integrable (fun x => ‖L.indicator (Ω.indicator u) x‖) :=
    ((integrable_indicator_iff hL.measurableSet).2
      (integrableOnIndicator_2 mvPowerSeriesPderiv hu hL cthickeningTsupport)).norm
  have hf : Integrable (K.indicator fun _ => M * C) :=
    (integrable_indicator_iff hasCompactSupportInProof_6.isCompact.measurableSet).2
      (integrableOn_const hasCompactSupportInProof_6.isCompact.measure_lt_top.ne)
  have hint : Integrable (Function.uncurry fun z x => (φ z * arithmeticHyperbolic_12 ρ s z x) • Ω.indicator u x)
      (volume.prod volume) := by
    refine (hf.mul_prod hg).mono' ?_ (Eventually.of_forall fun p => ?_)
    · show AEStronglyMeasurable (fun p : Space n × Space n =>
        (φ p.1 * arithmeticHyperbolic_12 ρ s p.1 p.2) • Ω.indicator u p.2) (volume.prod volume)
      exact (((hφ.comp continuous_fst).mul (continuousGt_11 hρ s)).aestronglyMeasurable).smul
        (aEStronglyMeasurableIndicator mvPowerSeriesPderiv hu).comp_snd
    · obtain ⟨z, x⟩ := p
      simp only [Function.uncurry_apply_pair]
      by_cases hz : z ∈ K
      · by_cases hx : dist x z < s
        · have hxL : x ∈ L := mem_cthickening_of_dist_le x z s K hz hx.le
          have h0 : 0 ≤ arithmeticHyperbolic_12 ρ s z x := valueNonneg_218 hρ s z x
          rw [indicator_of_mem hz, indicator_of_mem hxL, norm_smul, norm_mul, Real.norm_of_nonneg h0]
          gcongr
          · exact (norm_nonneg _).trans (hM z)
          · exact hM z
          · exact hC z x
        · rw [valueEqZero_416 hρ hs (not_lt.1 hx)]
          simp only [mul_zero, zero_smul, norm_zero]
          have hM0Impl : 0 ≤ M := (norm_nonneg _).trans (hM z)
          have hC0Impl : 0 ≤ C := (valueNonneg_218 hρ s z z).trans (hC z z)
          exact mul_nonneg (indicator_nonneg (fun _ _ => mul_nonneg hM0Impl hC0Impl) _) (norm_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hz]
        simp only [zero_mul, zero_smul, norm_zero]
        rw [indicator_of_notMem hz, zero_mul]
  calc ∫ z, φ z • arithmeticHyperbolic_10 ρ s (Ω.indicator u) z
        = ∫ z, ∫ x, (φ z * arithmeticHyperbolic_12 ρ s z x) • Ω.indicator u x := by
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          simp only [arithmeticHyperbolic_10, ← integral_smul, smul_smul]
    _ = ∫ x, ∫ z, (φ z * arithmeticHyperbolic_12 ρ s z x) • Ω.indicator u x := integral_integral_swap hint
    _ = ∫ x, (∫ z, φ z * arithmeticHyperbolic_12 ρ s z x) • Ω.indicator u x := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          exact integral_smul_const _ _

private theorem differentiableAtInProof_16 {g : Space n → ℂ} {L : Space n →L[ℝ] ℂ}
    {y : Space n} (hg : HasFDerivAt g L y) (hL : ∀ j, L (I • tendstoGtAtTop_3 j) = I * L (tendstoGtAtTop_3 j)) :
    DifferentiableAt ℂ g y := by
  let L' : Space n →L[ℂ] ℂ := ∑ j, L (tendstoGtAtTop_3 j) • ContinuousLinearMap.proj j
  have basisInProof_18 : ∀ v : Space n, L v = ∑ j, v j * L (tendstoGtAtTop_3 j) := by
    intro v
    have hvImpl : v = ∑ j, ((v j).re • tendstoGtAtTop_3 j + (v j).im • (I • tendstoGtAtTop_3 j)) := by
      ext k
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, tendstoGtAtTop_3]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    conv_lhs => rw [hvImpl]
    simp only [map_sum, map_add, map_smul, hL]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.real_smul, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im (v j)]
    ring
  have hres : L'.restrictScalars ℝ = L := by
    ext v
    simp [L', basisInProof_18 v, mul_comm]
  exact (hasFDerivAt_of_restrictScalars ℝ hg hres).differentiableAt

theorem differentiableAtIndicator {ρ : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) {Ω : Set (Space n)}
    (mvPowerSeriesPderiv : IsOpen Ω) {u : Space n → ℂ} (hu : LocallyIntegrableOn u Ω)
    (fderivInProof_21 : ∀ θ, ContDiffHasCompactSupportCondition Ω θ → ∀ j, ∫ y in Ω, u y * fderivInProof_2 θ y (tendstoGtAtTop_3 j) = 0) {s : ℝ} (hs : 0 < s)
    {y : Space n} (hy : closedBall y s ⊆ Ω) : DifferentiableAt ℂ (arithmeticHyperbolic_10 ρ s (Ω.indicator u)) y := by
  obtain ⟨δ, hδ, hAlgebraMapIdentity_49⟩ := (isCompact_closedBall y s).exists_cthickening_subset_open mvPowerSeriesPderiv hy
  rw [cthickening_closedBall hδ.le hs.le] at hAlgebraMapIdentity_49
  set L := closedBall y (δ + s) with hLdef
  have hL : IsCompact L := isCompact_closedBall y _
  have hLogEqS : HasCompactSupport ρ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall)
  have hNatDegreeStrictBound_2 : Differentiable ℝ ρ := hρ.1.differentiable (by simp)
  have continuousInProof_99 : Continuous (fderiv ℝ ρ) := hρ.1.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := continuousInProof_99.bounded_above_of_compact_support (hLogEqS.fderiv (𝕜 := ℝ))
  set c : ℝ := (s ^ (2 * n))⁻¹ with hc
  set D : Space n → Space n → Space n →L[ℝ] ℝ := fun w x =>
    c • (fderiv ℝ ρ (s⁻¹ • (x - w))).comp (s⁻¹ • ContinuousLinearMap.id ℝ (Space n)) with hD
  have hDx : ∀ w x, HasFDerivAt (fun x => arithmeticHyperbolic_12 ρ s w x) (D w x) x := by
    intro w x
    exact ((hNatDegreeStrictBound_2 _).hasFDerivAt.comp x (((hasFDerivAt_id x).sub_const w).const_smul s⁻¹)).const_mul c
  have hDw : ∀ w x, HasFDerivAt (fun w => arithmeticHyperbolic_12 ρ s w x) (-D w x) w := by
    intro w x
    have := ((hNatDegreeStrictBound_2 _).hasFDerivAt.comp w (((hasFDerivAt_id w).const_sub x).const_smul s⁻¹)).const_mul c
    convert this using 1
    · ext v
      rfl
    · ext v
      simp [hD, Pi.smul_apply]
  have hDist_12 : ∀ w x, s ≤ dist x w → D w x = 0 := by
    intro w x hwx
    have hnot : s⁻¹ • (x - w) ∉ tsupport ρ := by
      intro hmem
      have h1 := hρ.2.2.1 hmem
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), ← dist_eq_norm] at h1
      have : 1 ≤ s⁻¹ * dist x w := by
        rw [le_inv_mul_iff₀ hs]
        simpa using hwx
      linarith
    have : fderiv ℝ ρ (s⁻¹ • (x - w)) = 0 :=
      Function.notMem_support.1 fun h => hnot (support_fderiv_subset ℝ h)
    simp [hD, this]
  set subalgebraInProof_5 : ℝ := |c| * (B * |s⁻¹|)
  have hDle : ∀ w x, ‖D w x‖ ≤ subalgebraInProof_5 := by
    intro w x
    simp only [hD]
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul (hB _) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hB 0))
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  have hIntegrableIdentity : Integrable (fun x => ‖L.indicator (Ω.indicator u) x‖) :=
    ((integrable_indicator_iff hL.measurableSet).2
      (integrableOnIndicator_2 mvPowerSeriesPderiv hu hL hAlgebraMapIdentity_49)).norm
  have hum := aEStronglyMeasurableIndicator mvPowerSeriesPderiv hu
  have hDrestrict : ∀ w, Continuous fun x => D w x := by
    intro w
    exact ((continuousInProof_99.comp ((continuous_id.sub continuous_const).const_smul s⁻¹)).clm_comp
      continuous_const).const_smul c
  set F' : Space n → Space n → Space n →L[ℝ] ℂ := fun w x => (-D w x).smulRight (Ω.indicator u x)
  have hAEStronglyMeasurableEqBy_2 : ∀ w, AEStronglyMeasurable (F' w) volume := by
    intro w
    have hg : Continuous (Function.uncurry fun (A : Space n →L[ℝ] ℝ) (z : ℂ) => A.smulRight z) :=
      (ContinuousLinearMap.smulRightL ℝ (Space n) ℂ).continuous₂
    exact hg.comp_aestronglyMeasurable₂ (hDrestrict w).neg.aestronglyMeasurable hum
  have hbound : ∀ x, ∀ w ∈ ball y δ, ‖F' w x‖ ≤ subalgebraInProof_5 * ‖L.indicator (Ω.indicator u) x‖ := by
    intro x w hw
    simp only [F', ContinuousLinearMap.norm_smulRight_apply, norm_neg]
    by_cases hx : dist x w < s
    · have hxL : x ∈ L := by
        rw [hLdef, mem_closedBall]
        rw [mem_ball] at hw
        linarith [dist_triangle x w y]
      rw [indicator_of_mem hxL]
      gcongr
      exact hDle w x
    · rw [hDist_12 w x (not_lt.1 hx), norm_zero, zero_mul]
      exact mul_nonneg ((norm_nonneg _).trans (hDle w x)) (norm_nonneg _)
  have hIntegrableIdentity_7 : Integrable (F' y) :=
    (hIntegrableIdentity.const_mul subalgebraInProof_5).mono' (hAEStronglyMeasurableEqBy_2 y)
      (Eventually.of_forall fun x => hbound x y (mem_ball_self hδ))
  have hderiv : HasFDerivAt (arithmeticHyperbolic_10 ρ s (Ω.indicator u)) (∫ x, F' y x) y := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds y hδ)
      (Eventually.of_forall fun w => ?_) (integrableGtIndicator_3 hρ mvPowerSeriesPderiv hu hs hy)
      (hAEStronglyMeasurableEqBy_2 y) (Eventually.of_forall hbound) (hIntegrableIdentity.const_mul subalgebraInProof_5)
      (Eventually.of_forall fun x w _ => (hDw w x).smul_const _)
    exact ((continuousGt_11 hρ s).comp (Continuous.prodMk_right w)).aestronglyMeasurable.smul hum
  refine differentiableAtInProof_16 hderiv fun j => ?_
  set θ : Space n → ℂ := fun x => ((arithmeticHyperbolic_12 ρ s y x : ℝ) : ℂ) with hθ
  have hfd : ∀ x, fderiv ℝ θ x = Complex.ofRealCLM.comp (D y x) := fun x =>
    (Complex.ofRealCLM.hasFDerivAt.comp x (hDx y x)).fderiv
  have hsupp : tsupport θ ⊆ closedBall y s := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    by_contra hxb
    rw [mem_closedBall, not_le] at hxb
    exact hx (by simp [hθ, valueEqZero_416 hρ hs hxb.le])
  have hAevalNeZero_3 : ContDiffHasCompactSupportCondition Ω θ := by
    refine ⟨?_, IsCompact.of_isClosed_subset (isCompact_closedBall y s) (isClosed_tsupport θ) hsupp,
      hsupp.trans hy⟩
    exact Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (hρ.1.comp ((contDiff_id.sub contDiff_const).const_smul s⁻¹)))
  have hw := fderivInProof_21 θ hAevalNeZero_3 j
  rw [← integral_indicator mvPowerSeriesPderiv.measurableSet] at hw
  simp_rw [indicator_mul_left, fderivInProof_2, hfd] at hw
  have hav : ∀ v, Integrable fun x => Ω.indicator u x * ((D y x v : ℝ) : ℂ) := by
    intro v
    refine (hIntegrableIdentity_7.apply_continuousLinearMap v).neg.congr (Eventually.of_forall fun x => ?_)
    simp [F', Complex.real_smul, mul_comm]
  have basisInProof_18 : ∀ v, (∫ x, F' y x) v = -∫ x, Ω.indicator u x * ((D y x v : ℝ) : ℂ) := by
    intro v
    rw [ContinuousLinearMap.integral_apply hIntegrableIdentity_7, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [F', Complex.real_smul, mul_comm]
  have hsplit : (fun x => Ω.indicator u x *
      (((Complex.ofRealCLM.comp (D y x)) (tendstoGtAtTop_3 j) + I * (Complex.ofRealCLM.comp (D y x)) (I • tendstoGtAtTop_3 j)) / 2)) =
      fun x => (1 / 2 : ℂ) * (Ω.indicator u x * ((D y x (tendstoGtAtTop_3 j) : ℝ) : ℂ)) +
        (I / 2) * (Ω.indicator u x * ((D y x (I • tendstoGtAtTop_3 j) : ℝ) : ℂ)) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
    ring
  rw [hsplit, integral_add ((hav _).const_mul _) ((hav _).const_mul _), integral_const_mul,
    integral_const_mul] at hw
  rw [basisInProof_18, basisInProof_18]
  linear_combination (2 * I) * hw - (∫ x, Ω.indicator u x * ((D y x (I • tendstoGtAtTop_3 j) : ℝ) : ℂ)) * Complex.I_sq

end Arithmetic.Hyperbolic.ApplyContinuousLinearMapContinuousTheory
