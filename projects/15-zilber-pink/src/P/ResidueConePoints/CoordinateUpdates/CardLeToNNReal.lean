module

public import P.ResidueConePoints.CoordinateUpdates.MatrixCard
public import P.LogMeasureWeights.ConePointAverages.RangeMeasurePrime
public import P.LogMeasureWeights.ConePointAverages.ToNNReal
public import P.GaloisPrimeEstimates.ScaleParameters.PowLeAdd
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.MeasureEqLog
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.ECoeToNNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
  {n : ℕ} {T matrixInProof_20 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

omit [Fact p.Prime] in
open ZeroFreeHalfPlane.Cone in
theorem subEqMax (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    (toNNRealMin N ((fun _ => a) - fun _ => c) m μ : ℝ) =
      max ((N.card : ℝ) * (2 * min ((a m μ - c m μ : ℝ≥0) : ℝ) μ - (a m μ - c m μ : ℝ≥0)) - 2 * μ) 0 := by
  simp only [toNNRealMin, Pi.sub_apply, Finset.sum_const, nsmul_eq_mul, Real.coe_toNNReal']

omit [Fact p.Prime] in
open ZeroFreeHalfPlane.Cone in
theorem subLeCard_6 (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) (hca : c m μ ≤ a m μ)
    (hk : 3 ≤ N.card) {lo hi : ℝ}
    (hd : (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) :
    (toNNRealMin N ((fun _ => a) - fun _ => c) m μ : ℝ) ≤ N.card * ((a m μ : ℝ) - c m μ) ∧
      N.card * ((a m μ : ℝ) - c m μ) * μ - (Set.Icc lo hi).indicator (fun μ => 2 * hi * μ) μ ≤
        (toNNRealMin N ((fun _ => a) - fun _ => c) m μ : ℝ) * min hi μ := by
  rw [subEqMax]
  have hsub : ((a m μ - c m μ : ℝ≥0) : ℝ) = (a m μ : ℝ) - c m μ := NNReal.coe_sub hca
  rw [hsub]
  have hk0Impl : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  by_cases h0 : (a m μ : ℝ) - c m μ = 0
  · rw [h0]
    have hind : 0 ≤ (Set.Icc lo hi).indicator (fun μ => 2 * hi * μ) μ := by
      by_cases hm : μ ∈ Set.Icc lo hi
      · rw [Set.indicator_of_mem hm]
        have : 0 ≤ hi := le_trans hμ.le hm.2
        positivity
      · rw [Set.indicator_of_notMem hm]
    have hminImpl : min (0 : ℝ) μ = 0 := min_eq_left hμ.le
    rw [hminImpl]
    constructor
    · simp only [mul_zero, sub_zero, zero_sub]
      simp [max_eq_right (by linarith : -(2 * μ) ≤ 0)]
    · have : max ((N.card : ℝ) * (2 * 0 - 0) - 2 * μ) 0 = 0 := by
        simp only [mul_zero, sub_zero, zero_sub]; exact max_eq_right (by linarith)
      rw [this]; simp only [mul_zero, zero_mul, zero_sub]; linarith
  · obtain ⟨⟨hlo, hhi⟩, h2, h3⟩ := hd h0
    have hminImpl : min ((a m μ : ℝ) - c m μ) μ = (a m μ : ℝ) - c m μ := min_eq_left h3
    rw [hminImpl]
    have factorialInProof_2 : 2 * μ ≤ (N.card : ℝ) * ((a m μ : ℝ) - c m μ) := by
      rw [div_le_iff₀ hk0Impl] at h2; linarith
    have hmax : max ((N.card : ℝ) * (2 * ((a m μ : ℝ) - c m μ) - ((a m μ : ℝ) - c m μ)) - 2 * μ) 0 =
        (N.card : ℝ) * ((a m μ : ℝ) - c m μ) - 2 * μ := by
      rw [max_eq_left] <;> nlinarith
    rw [hmax, Set.indicator_of_mem (show μ ∈ Set.Icc lo hi from ⟨hlo, hhi⟩), min_eq_right hhi]
    constructor
    · linarith
    · nlinarith

open ZeroFreeHalfPlane.Cone ArithmeticProofFramework.PrimePowerModules MeasureTheory in
theorem cardLeMeasurePrime_3 (hW : IooCondition) {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) :
    (N.card : ℝ) * (∫ μ in windowRange p, ((a m μ : ℝ) - c m μ)) - 2 * hi ^ 2 ≤
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N ((fun _ => a) - fun _ => c) m)) (ZeroFreeHalfPlane.aevalEqRange p fun μ => min hi.toNNReal μ.toNNReal) := by
  have hIooIdentity : windowRange p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have := ZeroFreeHalfPlane.ComplexCarrier.isFiniteMeasureMeasure (p := p)
  have hHiNonneg : 0 < hi := lt_of_lt_of_le hlo hlh
  obtain ⟨B, hB⟩ := ha.2.1
  set k : ℝ := (N.card : ℝ) with hLogHeight_12
  have hk0Impl : 0 ≤ k := by positivity
  set d : ℝ → ℝ := fun μ => (a m μ : ℝ) - c m μ with vecMulVecInProof_2
  have hdm : Measurable d := ((ha.1 m).coe_nnreal_real).sub ((hc.1 m).coe_nnreal_real)
  have hd0Impl : ∀ μ, 0 ≤ d μ := fun μ => sub_nonneg.2 (by exact_mod_cast hca μ)
  have hdB : ∀ μ, d μ ≤ B := fun μ => by
    have h1 : (a m μ : ℝ) ≤ B := by exact_mod_cast hB m μ
    have h2 : (0 : ℝ) ≤ c m μ := (c m μ).2
    simp only [vecMulVecInProof_2]; linarith
  set f : ℝ → ℝ := fun μ => (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N ((fun _ => a) - fun _ => c) m) μ : ℝ) *
    (ZeroFreeHalfPlane.aevalEqRange p (fun μ => min hi.toNNReal μ.toNNReal) μ : ℝ) with hfdefImpl
  set g1 : ℝ → ℝ := (Set.Ioo 1 (p : ℝ)).indicator (fun μ => k * d μ * μ) with iooIndicator
  set g2 : ℝ → ℝ := (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)).indicator (fun μ => 2 * hi * μ) with cidxInProof
  have hMeasurePrimeGtLab : weightInner p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N ((fun _ => a) - fun _ => c) m)) (ZeroFreeHalfPlane.aevalEqRange p fun μ => min hi.toNNReal μ.toNNReal) =
      ∫ μ, f μ ∂logMeasure p := by
    simp only [weightInner, hfdefImpl]
  have hMatrixBound : ∀ μ, 0 < μ → (toNNRealMin N ((fun _ => a) - fun _ => c) m μ : ℝ) =
      max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := fun μ _ => by
    rw [subEqMax, NNReal.coe_sub (hca μ)]
  have hfr : ∀ μ, f μ = (Set.Ioo 1 (p : ℝ)).indicator
      (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min hi μ) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ windowRange p := hIooIdentity ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      simp only [hfdefImpl, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ', Set.indicator_of_mem hμ, NNReal.coe_min,
        Real.coe_toNNReal _ hHiNonneg.le, Real.coe_toNNReal _ hμ0.le]
      rw [hMatrixBound μ hμ0]
    · have hμ' : μ ∉ windowRange p := hIooIdentity ▸ hμ
      simp only [hfdefImpl, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ, NNReal.coe_zero,
        zero_mul]
  have hbnd : ∀ μ, 0 < μ → max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 ≤ k * d μ := by
    intro μ hμ0
    have := (subLeCard_6 N a c m hμ0 (hca μ) hk (hd μ)).1
    rw [hMatrixBound μ hμ0] at this; exact this
  have hfg : ∀ μ, g1 μ - g2 μ ≤ f μ := by
    intro μ
    rw [hfr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      have h2 := (subLeCard_6 N a c m hμ0 (hca μ) hk (hd μ)).2
      rw [hMatrixBound μ hμ0] at h2
      have hg2 : g2 μ = (Set.Icc lo hi).indicator (fun μ => 2 * hi * μ) μ := by
        simp only [cidxInProof]
        by_cases hI : μ ∈ Set.Icc lo hi
        · rw [Set.indicator_of_mem hI, Set.indicator_of_mem (show μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ) from ⟨hI, hμ⟩)]
        · rw [Set.indicator_of_notMem hI,
            Set.indicator_of_notMem (fun (h : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)) => hI h.1)]
      rw [hg2, Set.indicator_of_mem hμ]
      simp only [iooIndicator, Set.indicator_of_mem hμ]
      exact h2
    · simp only [iooIndicator, cidxInProof, Set.indicator_of_notMem hμ,
        Set.indicator_of_notMem (fun (h : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)) => hμ h.2)]
      simp
  have hIntegrableEqBy_2 : Integrable g1 (logMeasure p) := by
    refine Integrable.of_bound (((measurable_const.mul hdm).mul measurable_id).indicator
      measurableSet_Ioo).aestronglyMeasurable (k * B * p) (Filter.Eventually.of_forall fun μ => ?_)
    simp only [iooIndicator]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (by
        have := hd0Impl μ; have : (0 : ℝ) ≤ μ := le_of_lt (lt_trans zero_lt_one hμ.1); positivity)]
      have hB0 : (0 : ℝ) ≤ B := B.2
      have := hdB μ
      have h1 : k * d μ ≤ k * B := mul_le_mul_of_nonneg_left this hk0Impl
      have h2 : 0 ≤ k * d μ := mul_nonneg hk0Impl (hd0Impl μ)
      nlinarith [hμ.1, hμ.2]
    · rw [Set.indicator_of_notMem hμ, norm_zero]
      have hB0 : (0 : ℝ) ≤ B := B.2
      positivity
  have hIntegrableEqBy_3 : Integrable g2 (logMeasure p) := by
    refine Integrable.of_bound ((measurable_const.mul measurable_id).indicator
      (measurableSet_Icc.inter measurableSet_Ioo)).aestronglyMeasurable (2 * hi * hi)
      (Filter.Eventually.of_forall fun μ => ?_)
    simp only [cidxInProof]
    by_cases hμ : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)
    · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hμ.1.1])]
      nlinarith [hμ.1.2, hμ.1.1]
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have hfi : Integrable f (logMeasure p) := by
    have hmeas : Measurable fun μ => (Set.Ioo 1 (p : ℝ)).indicator
        (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min hi μ) μ := by
      refine Measurable.indicator ?_ measurableSet_Ioo
      refine Measurable.mul ?_ (measurable_const.min measurable_id)
      exact ((measurable_const.mul ((measurable_const.mul (hdm.min measurable_id)).sub hdm)).sub
        (measurable_const.mul measurable_id)).max measurable_const
    refine Integrable.of_bound (hmeas.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun μ => (hfr μ).symm))
      (k * B * hi) (Filter.Eventually.of_forall fun μ => ?_)
    rw [hfr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [Set.indicator_of_mem hμ, Real.norm_eq_abs]
      have h0 : 0 ≤ max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := le_max_right _ _
      have hm0 : 0 ≤ min hi μ := le_min hHiNonneg.le hμ0.le
      rw [abs_of_nonneg (mul_nonneg h0 hm0)]
      have h1 := hbnd μ hμ0
      have h2 : k * d μ ≤ k * B := mul_le_mul_of_nonneg_left (hdB μ) hk0Impl
      have h3 : min hi μ ≤ hi := min_le_left _ _
      calc max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min hi μ ≤ (k * B) * hi :=
            mul_le_mul (h1.trans h2) h3 hm0 (by have : (0 : ℝ) ≤ B := B.2; positivity)
        _ = k * B * hi := rfl
    · rw [Set.indicator_of_notMem hμ, norm_zero]
      have : (0 : ℝ) ≤ B := B.2
      positivity
  have hIooInProof_2 : ∀ μ, g1 μ ≠ 0 → 1 < μ ∧ μ < p := fun μ h => by
    by_contra hc'
    exact h (by simp only [iooIndicator]; exact Set.indicator_of_notMem (show μ ∉ Set.Ioo 1 (p : ℝ) from fun hm => hc' hm) _)
  have h1 : ∫ μ, g1 μ ∂logMeasure p = k * ∫ μ in windowRange p, d μ := by
    rw [measureEqIoi hIooInProof_2]
    have : ∫ μ in Set.Ioi (0 : ℝ), g1 μ / μ =
        ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioo 1 (p : ℝ)).indicator (fun μ => k * d μ) μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      simp only [iooIndicator]
      by_cases hm : μ ∈ Set.Ioo 1 (p : ℝ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        field_simp
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_div]
    rw [this, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.2 (show Set.Ioo 1 (p : ℝ) ⊆ Set.Ioi 0 from fun x hx => lt_trans zero_lt_one hx.1), hIooIdentity,
      integral_const_mul]
  have h2 : ∫ μ, g2 μ ∂logMeasure p ≤ 2 * hi ^ 2 := by
    have hIooInProof : ∀ μ, g2 μ ≠ 0 → 1 < μ ∧ μ < p := fun μ h => by
      by_contra hc'
      exact h (by
        simp only [cidxInProof]
        exact Set.indicator_of_notMem (show μ ∉ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ) from fun hm => hc' hm.2) _)
    rw [measureEqIoi hIooInProof]
    have : ∫ μ in Set.Ioi (0 : ℝ), g2 μ / μ =
        ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)).indicator (fun _ => 2 * hi) μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      simp only [cidxInProof]
      by_cases hm : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        field_simp
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_div]
    rw [this, setIntegral_indicator (measurableSet_Icc.inter measurableSet_Ioo), setIntegral_const, smul_eq_mul]
    have hsub : Set.Ioi (0 : ℝ) ∩ (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)) ⊆ Set.Icc lo hi := fun x hx => hx.2.1
    have hmono : volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ))) ≤ hi - lo := by
      calc _ ≤ volume.real (Set.Icc lo hi) := measureReal_mono hsub measure_Icc_lt_top.ne
        _ = hi - lo := Real.volume_real_Icc_of_le hlh
    have hnn : 0 ≤ volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ))) := measureReal_nonneg
    nlinarith
  calc k * (∫ μ in windowRange p, d μ) - 2 * hi ^ 2 ≤ ∫ μ, g1 μ ∂logMeasure p - ∫ μ, g2 μ ∂logMeasure p := by
        rw [h1]; exact sub_le_sub_left h2 _
    _ = ∫ μ, (g1 μ - g2 μ) ∂logMeasure p := (integral_sub hIntegrableEqBy_2 hIntegrableEqBy_3).symm
    _ ≤ ∫ μ, f μ ∂logMeasure p := integral_mono (hIntegrableEqBy_2.sub hIntegrableEqBy_3) hfi fun μ => hfg μ
    _ = _ := hMeasurePrimeGtLab.symm

open ZeroFreeHalfPlane.Cone ArithmeticProofFramework.PrimePowerModules MeasureTheory in
theorem measurePrimeLeCard (hW : IooCondition) {a c : ℕ → ℝ → ℝ≥0} (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {lo hi matrixInProof_20 : ℝ}
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) (hMatrixBound_2 : ∀ μ, (a m μ : ℝ) ≤ matrixInProof_20) :
    weightMass p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N ((fun _ => a) - fun _ => c) m)) ≤ N.card * matrixInProof_20 * Real.log p := by
  have hIooIdentity : windowRange p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have := ZeroFreeHalfPlane.ComplexCarrier.isFiniteMeasureMeasure (p := p)
  have hMatrixNonneg_2 : 0 ≤ matrixInProof_20 := le_trans (a m 0).2 (hMatrixBound_2 0)
  have hptImpl : ∀ μ, (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N ((fun _ => a) - fun _ => c) m) μ : ℝ) ≤ N.card * matrixInProof_20 := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ windowRange p := hIooIdentity ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ']
      have h1 := (subLeCard_6 N a c m hμ0 (hca μ) hk (hd μ)).1
      have h2 : (a m μ : ℝ) - c m μ ≤ matrixInProof_20 := by
        have := hMatrixBound_2 μ; have : (0 : ℝ) ≤ c m μ := (c m μ).2; linarith
      have h3 : (N.card : ℝ) * ((a m μ : ℝ) - c m μ) ≤ N.card * matrixInProof_20 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    · have hμ' : μ ∉ windowRange p := hIooIdentity ▸ hμ
      rw [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ', NNReal.coe_zero]
      positivity
  calc weightMass p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N ((fun _ => a) - fun _ => c) m))
      ≤ ∫ _, (N.card * matrixInProof_20 : ℝ) ∂logMeasure p :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall hptImpl)
    _ = N.card * matrixInProof_20 * Real.log p := by
        rw [integral_const, smul_eq_mul, ZeroFreeHalfPlane.ComplexCarrier.measureEqLog]; ring

open ZeroFreeHalfPlane.Cone ArithmeticProofFramework.PrimePowerModules MeasureTheory in
theorem cardBound_88 (hW : IooCondition) {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    (hac : ∀ i, ∀ μ ∈ windowRange p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ windowRange p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)) :
    (N.card : ℝ) * eNNRealLeMetric p n c ≤ eNNRealLeMetric p n (coneInProof_7 N (fun _ => a) fun _ => c) := by
  obtain ⟨-, hC⟩ := cardIdentity_15 (N := N) hW ha hc hac hk hd
  have hMeasurableConditionIdentity : MeasurableCondition n (coneInProof_7 N (fun _ => a) fun _ => c) :=
    measurableCondition_5 hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  simp only [Cone.eNNRealLeMetric, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [weightMass]
  rw [← integral_const_mul]
  refine integral_mono ((integrableGtMeasure_3 (filterInProof_9 hc i).1).const_mul _) (integrableGtMeasure_3 (filterInProof_9 hMeasurableConditionIdentity i).1) fun μ => ?_
  by_cases hμ : μ ∈ windowRange p
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
    rw [(hC i μ hμ).2]
    push_cast
    have : (0 : ℝ) ≤ toNNRealInProof_6 N.card a c i μ := NNReal.coe_nonneg _
    have : (0 : ℝ) ≤ N.card := by positivity
    nlinarith
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]

open Classical ZeroFreeHalfPlane.Cone ArithmeticProofFramework.PrimePowerModules in
theorem cardLeToNNReal (hW : IooCondition) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hb : ∀ α, MeasurableCondition n (b α)) (hMatrixBound_2 : ∀ α m μ, (b α m μ : ℝ) ≤ matrixInProof_20)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (hk : 3 ≤ N.card)
    (hMatrixBound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ matrixInProof_20) :
    2 * N.card * (hi * coneInProof_15 p n (fun b' : σ₁ => b (some (.inr b'))) + rangeInProof_6 p n (b none) (b (some (.inr j)))) -
        100 * matrixInProof_20 ^ 2 * T ^ 2 ≤
      2 * (hi.toNNReal * eNNRealLeMetric p n (coneInProof_7 N (fun _ => b none) fun _ => b (some (.inr j))) +
          ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N ((fun _ => b none) - fun _ => b (some (.inr j))) m))
            (ZeroFreeHalfPlane.aevalEqRange p fun μ => min hi.toNNReal μ.toNNReal) +
          N.card * hi.toNNReal * ∑ b' ∈ Finset.univ.filter (· ≠ j), eNNRealLeMetric p n (b (some (.inr b'))) -
          3 * hi.toNNReal * rangeMeasurePrime p n N (fun _ => b none) (fun _ => b (some (.inr j))) / (N.card - 2)) := by
  set a := b none with hAEqAdd_2
  set c := b (some (.inr j)) with hCEqAdd
  have ha := hb none
  have hc := hb (some (.inr j))
  have hHiNonneg : 0 < hi := lt_of_lt_of_le hlo hlh
  have hMatrixNonneg_2 : 0 ≤ matrixInProof_20 := le_trans hHiNonneg.le hhi
  have ht : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ hHiNonneg.le
  rw [ht]
  have hk3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  set k : ℝ := (N.card : ℝ) with hLogHeight_12
  have hca : ∀ m μ, c m μ ≤ a m μ := fun m μ => (hint m μ).1
  have hd : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ := hMatrixBound
  have hC : k * eNNRealLeMetric p n c ≤ eNNRealLeMetric p n (coneInProof_7 N (fun _ => a) fun _ => c) := by
    refine cardBound_88 N hW ha hc (fun i μ _ => hint i μ) hk fun m μ _ => ?_
    by_cases h0 : (a m μ : ℝ) - c m μ = 0
    · left; exact_mod_cast (sub_eq_zero.1 h0)
    · right; exact (hMatrixBound m μ h0).2
  have hP : k * rangeInProof_6 p n a c - 2 * n * hi ^ 2 ≤
      ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N ((fun _ => a) - fun _ => c) m))
        (ZeroFreeHalfPlane.aevalEqRange p fun μ => min hi.toNNReal μ.toNNReal) := by
    have h1 : ∀ m ∈ Finset.range n, k * (∫ μ in windowRange p, ((a m μ : ℝ) - c m μ)) - 2 * hi ^ 2 ≤
        weightInner p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N ((fun _ => a) - fun _ => c) m)) (ZeroFreeHalfPlane.aevalEqRange p fun μ => min hi.toNNReal μ.toNNReal) :=
      fun m _ => cardLeMeasurePrime_3 N hW ha hc m (hca m) hk hlo hlh (hd m)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    simp only [rangeInProof_6]
    linarith
  have hLogEqLogNonneg_2 : (1 : ℝ) / 2 ≤ Real.log p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have := Real.log_le_log (by norm_num) hp2
    linarith [Real.log_two_gt_d9]
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hLogBound_39 : (n : ℝ) ≤ 2 * T := by nlinarith
  have hG : rangeMeasurePrime p n N (fun _ => a) (fun _ => c) ≤ k * matrixInProof_20 * T := by
    have h1 : ∀ m ∈ Finset.range n, weightMass p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N ((fun _ => a) - fun _ => c) m)) ≤
        k * matrixInProof_20 * Real.log p :=
      fun m _ => measurePrimeLeCard N hW m (hca m) hk (hd m) (fun μ => hMatrixBound_2 none m μ)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h3 : (n : ℝ) * (k * matrixInProof_20 * Real.log p) ≤ k * matrixInProof_20 * T := by
      have : 0 ≤ k * matrixInProof_20 := by positivity
      nlinarith
    simp only [rangeMeasurePrime]
    linarith
  have hG' : 3 * hi * rangeMeasurePrime p n N (fun _ => a) (fun _ => c) / (k - 2) ≤ 9 * matrixInProof_20 ^ 2 * T := by
    have hk2Impl : 0 < k - 2 := by linarith
    rw [div_le_iff₀ hk2Impl]
    have h1 : 3 * hi * rangeMeasurePrime p n N (fun _ => a) (fun _ => c) ≤ 3 * hi * (k * matrixInProof_20 * T) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    have h2 : hi * matrixInProof_20 ≤ matrixInProof_20 ^ 2 := by nlinarith
    have hT0Impl : 0 ≤ T := by linarith
    have h3 : 3 * hi * (k * matrixInProof_20 * T) ≤ 9 * matrixInProof_20 ^ 2 * T * (k - 2) := by
      have : 3 * hi * (k * matrixInProof_20 * T) = 3 * k * T * (hi * matrixInProof_20) := by ring
      rw [this]
      have h4 : 3 * k * T * (hi * matrixInProof_20) ≤ 3 * k * T * matrixInProof_20 ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : 3 * k * T * matrixInProof_20 ^ 2 ≤ 9 * matrixInProof_20 ^ 2 * T * (k - 2) := by
        have : 0 ≤ matrixInProof_20 ^ 2 * T := by positivity
        nlinarith
      linarith
    linarith
  have hsplit : coneInProof_15 p n (fun b' : σ₁ => b (some (.inr b'))) =
      eNNRealLeMetric p n c + ∑ b' ∈ Finset.univ.filter (· ≠ j), eNNRealLeMetric p n (b (some (.inr b'))) := by
    rw [Finset.filter_ne', coneInProof_15, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [hsplit]
  have hPowLeJ_5 : 4 * n * hi ^ 2 + 18 * matrixInProof_20 ^ 2 * T ≤ 100 * matrixInProof_20 ^ 2 * T ^ 2 := by
    have h1 : hi ^ 2 ≤ matrixInProof_20 ^ 2 := by nlinarith
    have h2 : (n : ℝ) * hi ^ 2 ≤ 2 * T * matrixInProof_20 ^ 2 := by nlinarith
    have h3 : T ≤ T ^ 2 := by nlinarith
    have h4 : matrixInProof_20 ^ 2 * T ≤ matrixInProof_20 ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith
  have hCm : hi * (k * eNNRealLeMetric p n c) ≤ hi * eNNRealLeMetric p n (coneInProof_7 N (fun _ => a) fun _ => c) :=
    mul_le_mul_of_nonneg_left hC hHiNonneg.le
  nlinarith

end ZeroFreeHalfPlane.ECoeToNNRealTheory
