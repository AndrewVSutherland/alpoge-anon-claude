module
public import P.ResidueConePoints.CoordinateUpdates.CardLeToNNReal

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal

namespace ZeroFreeHalfPlane.Field.VolumeRealIccOfLeMeasureIccLtTopTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction BinaryForms ZeroFreeHalfPlane.Cone MeasureTheory

variable {p : ℕ} [Fact p.Prime] {n : ℕ} (N : Finset (OnePoint (ZMod p)))

theorem cardLeMeasurePrime_2 (hW : IooCondition) {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {matrixInProof_20 : ℝ} (hMatrixNonneg_2 : 0 ≤ matrixInProof_20) (t : ℝ≥0)
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (0 ≤ μ ∧ μ ≤ matrixInProof_20) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) :
    (N.card : ℝ) * weightInner p (ZeroFreeHalfPlane.aevalEqRange p fun μ => a m μ - c m μ) (ZeroFreeHalfPlane.aevalEqRange p fun μ => min t μ.toNNReal) -
        2 * t * matrixInProof_20 ≤
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N ((fun _ => a) - fun _ => c) m)) (ZeroFreeHalfPlane.aevalEqRange p fun μ => min t μ.toNNReal) := by
  have hIooIdentity : windowRange p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have := ZeroFreeHalfPlane.ComplexCarrier.isFiniteMeasureMeasure (p := p)
  obtain ⟨B, hB⟩ := ha.2.1
  have hMatrixIdentity_3 : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  set k : ℝ := (N.card : ℝ) with hLogHeight_12
  have hk0Impl : 0 ≤ k := hMatrixIdentity_3.le
  have ht0Impl : (0 : ℝ) ≤ t := t.2
  have hB0 : (0 : ℝ) ≤ B := B.2
  set d : ℝ → ℝ := fun μ => (a m μ : ℝ) - c m μ with vecMulVecInProof_2
  have hdm : Measurable d := ((ha.1 m).coe_nnreal_real).sub ((hc.1 m).coe_nnreal_real)
  have hd0Impl : ∀ μ, 0 ≤ d μ := fun μ => sub_nonneg.2 (by exact_mod_cast hca μ)
  have hdB : ∀ μ, d μ ≤ B := fun μ => by
    have h1 : (a m μ : ℝ) ≤ B := by exact_mod_cast hB m μ
    have h2 : (0 : ℝ) ≤ c m μ := (c m μ).2
    simp only [vecMulVecInProof_2]; linarith
  set f : ℝ → ℝ := fun μ => (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N ((fun _ => a) - fun _ => c) m) μ : ℝ) *
    (ZeroFreeHalfPlane.aevalEqRange p (fun μ => min t μ.toNNReal) μ : ℝ) with hfdefImpl
  set q : ℝ → ℝ := fun μ => (ZeroFreeHalfPlane.aevalEqRange p (fun μ => a m μ - c m μ) μ : ℝ) *
    (ZeroFreeHalfPlane.aevalEqRange p (fun μ => min t μ.toNNReal) μ : ℝ) with rangePolynomial_2
  set g : ℝ → ℝ := (Set.Icc 0 matrixInProof_20 ∩ Set.Ioo 1 (p : ℝ)).indicator (fun μ => 2 * (t : ℝ) * μ) with hgdef
  have hpf : weightInner p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N ((fun _ => a) - fun _ => c) m)) (ZeroFreeHalfPlane.aevalEqRange p fun μ => min t μ.toNNReal) =
      ∫ μ, f μ ∂logMeasure p := by simp only [weightInner, hfdefImpl]
  have hpq : weightInner p (ZeroFreeHalfPlane.aevalEqRange p fun μ => a m μ - c m μ) (ZeroFreeHalfPlane.aevalEqRange p fun μ => min t μ.toNNReal) =
      ∫ μ, q μ ∂logMeasure p := by simp only [weightInner, rangePolynomial_2]
  have hMatrixBound : ∀ μ, (toNNRealMin N ((fun _ => a) - fun _ => c) m μ : ℝ) =
      max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := fun μ => by
    rw [ECoeToNNRealTheory.subEqMax, NNReal.coe_sub (hca μ)]
  have hfr : ∀ μ, f μ = (Set.Ioo 1 (p : ℝ)).indicator
      (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min (t : ℝ) μ) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ windowRange p := hIooIdentity ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      simp only [hfdefImpl, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ', Set.indicator_of_mem hμ, NNReal.coe_min,
        Real.coe_toNNReal _ hμ0.le]
      rw [hMatrixBound μ]
    · have hμ' : μ ∉ windowRange p := hIooIdentity ▸ hμ
      simp only [hfdefImpl, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ, NNReal.coe_zero,
        zero_mul]
  have hqr : ∀ μ, q μ = (Set.Ioo 1 (p : ℝ)).indicator (fun μ => d μ * min (t : ℝ) μ) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ windowRange p := hIooIdentity ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      simp only [rangePolynomial_2, vecMulVecInProof_2, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ', Set.indicator_of_mem hμ, NNReal.coe_min,
        Real.coe_toNNReal _ hμ0.le, NNReal.coe_sub (hca μ)]
    · have hμ' : μ ∉ windowRange p := hIooIdentity ▸ hμ
      simp only [rangePolynomial_2, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ, NNReal.coe_zero,
        zero_mul]
  have hfg : ∀ μ, k * q μ - g μ ≤ f μ := by
    intro μ
    rw [hfr μ, hqr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ]
      have hmt : min (t : ℝ) μ ≤ t := min_le_left _ _
      have hm0 : 0 ≤ min (t : ℝ) μ := le_min ht0Impl hμ0.le
      have hg0 : 0 ≤ g μ := by
        simp only [hgdef]
        exact Set.indicator_nonneg (fun x hx => mul_nonneg (mul_nonneg (by norm_num) ht0Impl)
          (by linarith [hx.2.1])) μ
      by_cases h0 : d μ = 0
      · have h1 := mul_nonneg (le_max_right (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0) hm0
        have h2 : k * (d μ * min (t : ℝ) μ) = 0 := by rw [h0]; ring
        linarith
      · obtain ⟨⟨hEraseLeadNatDegreeLe, hμB⟩, h2, h3⟩ := hd μ h0
        change 2 * μ / k ≤ d μ at h2
        change d μ ≤ μ at h3
        have factorialInProof_2 : 2 * μ ≤ k * d μ := by
          rw [div_le_iff₀ hMatrixIdentity_3] at h2; linarith
        rw [min_eq_left h3, max_eq_left (by linarith)]
        have hgvImpl : g μ = 2 * t * μ := by
          simp only [hgdef]; exact Set.indicator_of_mem
            (show μ ∈ Set.Icc 0 matrixInProof_20 ∩ Set.Ioo 1 (p : ℝ) from ⟨⟨hEraseLeadNatDegreeLe, hμB⟩, hμ⟩) _
        rw [hgvImpl]
        nlinarith [mul_le_mul_of_nonneg_left hmt hμ0.le]
    · rw [Set.indicator_of_notMem hμ, Set.indicator_of_notMem hμ]
      have hg : g μ = 0 := by
        simp only [hgdef]; exact Set.indicator_of_notMem (fun hm => hμ hm.2) _
      rw [hg]; simp
  have hminImpl : Measurable fun μ : ℝ => min (t : ℝ) μ := measurable_const.min measurable_id
  have hfi : Integrable f (logMeasure p) := by
    have hmeas : Measurable fun μ => (Set.Ioo 1 (p : ℝ)).indicator
        (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min (t : ℝ) μ) μ := by
      refine Measurable.indicator ?_ measurableSet_Ioo
      refine Measurable.mul ?_ hminImpl
      exact ((measurable_const.mul ((measurable_const.mul (hdm.min measurable_id)).sub hdm)).sub
        (measurable_const.mul measurable_id)).max measurable_const
    refine Integrable.of_bound
      (hmeas.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun μ => (hfr μ).symm))
      (k * B * t) (Filter.Eventually.of_forall fun μ => ?_)
    rw [hfr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [Set.indicator_of_mem hμ, Real.norm_eq_abs]
      have h0 : 0 ≤ max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := le_max_right _ _
      have hm0 : 0 ≤ min (t : ℝ) μ := le_min ht0Impl hμ0.le
      rw [abs_of_nonneg (mul_nonneg h0 hm0)]
      have h1 : max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 ≤ k * B := by
        refine max_le ?_ (by positivity)
        have h2 : 2 * min (d μ) μ - d μ ≤ B := by
          have := hdB μ; have : min (d μ) μ ≤ d μ := min_le_left _ _
          linarith
        have := mul_le_mul_of_nonneg_left h2 hk0Impl
        linarith
      exact mul_le_mul h1 (min_le_left _ _) hm0 (by positivity)
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have hDegreeOfNeZero : Integrable q (logMeasure p) := by
    refine Integrable.of_bound ((((hdm.mul hminImpl).indicator measurableSet_Ioo).aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun μ => (hqr μ).symm)) (B * t) (Filter.Eventually.of_forall fun μ => ?_)
    rw [hqr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      have hm0 : 0 ≤ min (t : ℝ) μ := le_min ht0Impl hμ0.le
      rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hd0Impl μ) hm0)]
      exact mul_le_mul (hdB μ) (min_le_left _ _) hm0 hB0
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have hgi : Integrable g (logMeasure p) := by
    refine Integrable.of_bound ((measurable_const.mul measurable_id).indicator
      (measurableSet_Icc.inter measurableSet_Ioo)).aestronglyMeasurable (2 * t * matrixInProof_20)
      (Filter.Eventually.of_forall fun μ => ?_)
    simp only [hgdef]
    by_cases hμ : μ ∈ Set.Icc 0 matrixInProof_20 ∩ Set.Ioo 1 (p : ℝ)
    · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hμ.1.1])]
      nlinarith [hμ.1.2, hμ.1.1]
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have hg2 : ∫ μ, g μ ∂logMeasure p ≤ 2 * t * matrixInProof_20 := by
    have hvan : ∀ μ, g μ ≠ 0 → 1 < μ ∧ μ < p := fun μ hNeInProof => by
      by_contra hc'
      exact hNeInProof (by
        simp only [hgdef]
        exact Set.indicator_of_notMem
          (show μ ∉ Set.Icc 0 matrixInProof_20 ∩ Set.Ioo 1 (p : ℝ) from fun hm => hc' hm.2) _)
    rw [measureEqIoi hvan]
    have : ∫ μ in Set.Ioi (0 : ℝ), g μ / μ =
        ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc 0 matrixInProof_20 ∩ Set.Ioo 1 (p : ℝ)).indicator (fun _ => 2 * (t : ℝ)) μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      simp only [hgdef]
      by_cases hm : μ ∈ Set.Icc 0 matrixInProof_20 ∩ Set.Ioo 1 (p : ℝ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        field_simp
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_div]
    rw [this, setIntegral_indicator (measurableSet_Icc.inter measurableSet_Ioo), setIntegral_const,
      smul_eq_mul]
    have hsub : Set.Ioi (0 : ℝ) ∩ (Set.Icc 0 matrixInProof_20 ∩ Set.Ioo 1 (p : ℝ)) ⊆ Set.Icc 0 matrixInProof_20 := fun x hx => hx.2.1
    have hmono : volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc 0 matrixInProof_20 ∩ Set.Ioo 1 (p : ℝ))) ≤ matrixInProof_20 - 0 := by
      calc _ ≤ volume.real (Set.Icc 0 matrixInProof_20) := measureReal_mono hsub measure_Icc_lt_top.ne
        _ = matrixInProof_20 - 0 := Real.volume_real_Icc_of_le hMatrixNonneg_2
    have hnn : 0 ≤ volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc 0 matrixInProof_20 ∩ Set.Ioo 1 (p : ℝ))) := measureReal_nonneg
    nlinarith
  have hmono : ∫ μ, (k * q μ - g μ) ∂logMeasure p ≤ ∫ μ, f μ ∂logMeasure p :=
    integral_mono ((hDegreeOfNeZero.const_mul k).sub hgi) hfi fun μ => hfg μ
  rw [integral_sub (hDegreeOfNeZero.const_mul k) hgi, integral_const_mul] at hmono
  rw [hpf, hpq]
  linarith

end ZeroFreeHalfPlane.Field.VolumeRealIccOfLeMeasureIccLtTopTheory

namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction BinaryForms ZeroFreeHalfPlane.Cone

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {T matrixInProof_20 : ℝ}

theorem cardLeRange (hW : IooCondition) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) {a c : ℕ → ℝ → ℝ≥0}
    (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (hALeB : ∀ m μ, (a m μ : ℝ) ≤ matrixInProof_20)
    (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card)
    (hMatrixBound : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      μ ≤ matrixInProof_20 ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ matrixInProof_20) :
    N.card * (t * eNNRealLeMetric p n c + ∑ m ∈ Finset.range n,
        weightInner p (ZeroFreeHalfPlane.aevalEqRange p fun μ => a m μ - c m μ) (ZeroFreeHalfPlane.aevalEqRange p fun μ => min t μ.toNNReal)) - 50 * matrixInProof_20 ^ 2 * T ^ 2 ≤
      t * eNNRealLeMetric p n (coneInProof_7 N (fun _ => a) fun _ => c) +
        ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N ((fun _ => a) - fun _ => c) m))
          (ZeroFreeHalfPlane.aevalEqRange p fun μ => min t μ.toNNReal) -
        3 * t * rangeMeasurePrime p n N (fun _ => a) (fun _ => c) / (N.card - 2) := by
  have hk3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  set k : ℝ := (N.card : ℝ) with hLogHeight_12
  have hca : ∀ m μ, c m μ ≤ a m μ := fun m μ => (hint m μ).1
  have hMatrixNonneg_2 : 0 ≤ matrixInProof_20 := le_trans (a 0 0).2 (hALeB 0 0)
  have ht0Impl : (0 : ℝ) ≤ t := t.2
  have hd : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (0 ≤ μ ∧ μ ≤ matrixInProof_20) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ := by
    intro m μ h0
    obtain ⟨h1, h2, h3⟩ := hMatrixBound m μ h0
    have h4 : (0 : ℝ) ≤ (a m μ : ℝ) - c m μ := sub_nonneg.2 (by exact_mod_cast hca m μ)
    exact ⟨⟨le_trans h4 h3, h1⟩, h2, h3⟩
  have hC : k * eNNRealLeMetric p n c ≤ eNNRealLeMetric p n (coneInProof_7 N (fun _ => a) fun _ => c) := by
    refine ECoeToNNRealTheory.cardBound_88 N hW ha hc (fun i μ _ => hint i μ) hk fun m μ _ => ?_
    by_cases h0 : (a m μ : ℝ) - c m μ = 0
    · left; exact_mod_cast (sub_eq_zero.1 h0)
    · right; exact (hMatrixBound m μ h0).2
  have hENNRealGt : (t : ℝ) * (k * eNNRealLeMetric p n c) ≤ t * eNNRealLeMetric p n (coneInProof_7 N (fun _ => a) fun _ => c) :=
    mul_le_mul_of_nonneg_left hC ht0Impl
  have hP : k * ∑ m ∈ Finset.range n,
        weightInner p (ZeroFreeHalfPlane.aevalEqRange p fun μ => a m μ - c m μ) (ZeroFreeHalfPlane.aevalEqRange p fun μ => min t μ.toNNReal) - 2 * n * t * matrixInProof_20 ≤
      ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N ((fun _ => a) - fun _ => c) m))
        (ZeroFreeHalfPlane.aevalEqRange p fun μ => min t μ.toNNReal) := by
    have h1 : ∀ m ∈ Finset.range n,
        k * weightInner p (ZeroFreeHalfPlane.aevalEqRange p fun μ => a m μ - c m μ) (ZeroFreeHalfPlane.aevalEqRange p fun μ => min t μ.toNNReal) - 2 * t * matrixInProof_20 ≤
          weightInner p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N ((fun _ => a) - fun _ => c) m)) (ZeroFreeHalfPlane.aevalEqRange p fun μ => min t μ.toNNReal) :=
      fun m _ => VolumeRealIccOfLeMeasureIccLtTopTheory.cardLeMeasurePrime_2 N hW ha hc m (hca m) hk hMatrixNonneg_2 t (hd m)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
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
      fun m _ => ECoeToNNRealTheory.measurePrimeLeCard N hW m (hca m) hk (hd m) (fun μ => hALeB m μ)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h3 : (n : ℝ) * (k * matrixInProof_20 * Real.log p) ≤ k * matrixInProof_20 * T := by
      have : 0 ≤ k * matrixInProof_20 := by positivity
      nlinarith
    simp only [rangeMeasurePrime]
    linarith
  have hG' : 3 * t * rangeMeasurePrime p n N (fun _ => a) (fun _ => c) / (k - 2) ≤ 9 * matrixInProof_20 ^ 2 * T := by
    have hk2Impl : 0 < k - 2 := by linarith
    rw [div_le_iff₀ hk2Impl]
    have h1 : 3 * (t : ℝ) * rangeMeasurePrime p n N (fun _ => a) (fun _ => c) ≤ 3 * t * (k * matrixInProof_20 * T) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    have h2 : (t : ℝ) * matrixInProof_20 ≤ matrixInProof_20 ^ 2 := by nlinarith
    have hT0Impl : 0 ≤ T := by linarith
    have h3 : 3 * (t : ℝ) * (k * matrixInProof_20 * T) ≤ 9 * matrixInProof_20 ^ 2 * T * (k - 2) := by
      have : 3 * (t : ℝ) * (k * matrixInProof_20 * T) = 3 * k * T * (t * matrixInProof_20) := by ring
      rw [this]
      have h4 : 3 * k * T * ((t : ℝ) * matrixInProof_20) ≤ 3 * k * T * matrixInProof_20 ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : 3 * k * T * matrixInProof_20 ^ 2 ≤ 9 * matrixInProof_20 ^ 2 * T * (k - 2) := by
        have : 0 ≤ matrixInProof_20 ^ 2 * T := by positivity
        nlinarith
      linarith
    linarith
  have hnB : 2 * n * t * matrixInProof_20 ≤ 4 * matrixInProof_20 ^ 2 * T := by
    have h1 : (t : ℝ) * matrixInProof_20 ≤ matrixInProof_20 ^ 2 := by nlinarith
    have h2 : 2 * (n : ℝ) * ((t : ℝ) * matrixInProof_20) ≤ 2 * n * matrixInProof_20 ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * (n : ℝ) * matrixInProof_20 ^ 2 ≤ 2 * (2 * T) * matrixInProof_20 ^ 2 := by
      have : 0 ≤ matrixInProof_20 ^ 2 := by positivity
      nlinarith
    nlinarith
  have hTT : 13 * matrixInProof_20 ^ 2 * T ≤ 50 * matrixInProof_20 ^ 2 * T ^ 2 := by
    have : 0 ≤ matrixInProof_20 ^ 2 := by positivity
    have : T ≤ T ^ 2 := by nlinarith
    nlinarith
  linarith

end ZeroFreeHalfPlane.Field
