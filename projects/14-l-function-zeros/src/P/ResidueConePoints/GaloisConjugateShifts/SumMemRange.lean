module

public import P.ResidueConePoints.GaloisConjugateShifts.Slice
public import P.ResidueConePoints.GaloisConjugateShifts.TendstoGtElimDistinct
public import P.ResidueConePoints.GaloisConjugateShifts.InfinitePlaceLeLogHeight
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ExpAddCircle

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section SignTypeValCondition

variable {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}

theorem measurableMatrix_3 (P : MatrixInProof) (h η : ℝ) (j : ℕ) : Measurable (MatrixInProof.of_applyInProof P h η j) := by
  unfold MatrixInProof.of_applyInProof
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  have hg : Measurable fun μ : ℝ => Real.log (μ / h) / η :=
    (Real.measurable_log.comp (measurable_id.div_const h)).div_const η
  exact (measurable_from_top (f := fun z : ℤ => P j (z - 1))).comp (Int.measurable_ceil.comp hg)

theorem measurableSlice {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (D : ℕ) (Θ : ℝ) (α j : ℕ) :
    Measurable (slice D Θ (artinLSeries_7 (n := k) f h η r h β i) α j) := by
  have hc : Measurable (matrixOfApply_2 (n := k) f h η β.1 j) := by
    have : matrixOfApply_2 (n := k) f h η β.1 j = fun μ => ∑ k' : Fin k, MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 fun k'' => f β.1 k'' - k') h η j μ := by
      funext μ
      simp [matrixOfApply_2, Finset.sum_apply]
    rw [this]
    exact Finset.measurable_sum _ fun k' _ => measurableMatrix_3 _ _ _ _
  have hb : Measurable (matrixOfApply f h η β j) := measurableMatrix_3 _ _ _ _
  have hcoefImpl : Measurable fun μ : ℝ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ProjectiveLineCones.matrixZMod r i).toNNReal := by
    fun_prop
  have mulLeAdd : Measurable (artinLSeries_7 (n := k) f h η r h β i j) := by
    show Measurable fun μ => matrixOfApply_2 (n := k) f h η β.1 j μ +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ProjectiveLineCones.matrixZMod r i).toNNReal * matrixOfApply f h η β j μ
    exact hc.add (hcoefImpl.mul hb)
  unfold slice
  exact measurable_const.min (measurable_real_toNNReal.comp
    (((measurable_const.mul (measurable_coe_nnreal_real.comp mulLeAdd)).div_const Θ).sub_const _))

theorem sliceLeOne (D : ℕ) (Θ : ℝ) (a : ℕ → ℝ → ℝ≥0) (α j : ℕ) (μ : ℝ) : (slice D Θ a α j μ : ℝ) ≤ 1 := by
  unfold slice
  exact_mod_cast min_le_left _ _

theorem matrixLeOne_7 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 g) h η j μ : ℝ) ≤ 1 := by
  unfold MatrixInProof.of_applyInProof MatrixInProof.matrixInProof_42
  split_ifs <;> simp

theorem measureBound_5 (p : ℕ) [Fact p.Prime] (hh : 0 < h) (hβ : 0 ≤ β₀) :
    (logMeasure p).real (Set.Ioc h (h * Real.exp β₀)) ≤ β₀ := by
  have hsub : Set.Ioc h (h * Real.exp β₀) ⊆ Real.log ⁻¹' Set.Ioc (Real.log h) (Real.log h + β₀) := by
    intro μ hμ
    have hμ0 : 0 < μ := hh.trans hμ.1
    refine ⟨Real.log_lt_log hh hμ.1, ?_⟩
    calc Real.log μ ≤ Real.log (h * Real.exp β₀) := Real.log_le_log hμ0 hμ.2
      _ = Real.log h + β₀ := by rw [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hmapImpl : logMeasure p (Real.log ⁻¹' Set.Ioc (Real.log h) (Real.log h + β₀)) ≤ ENNReal.ofReal β₀ := by
    rw [← Measure.map_apply Real.measurable_log measurableSet_Ioc, ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.measureEqVolume (p := p)]
    calc (volume.restrict (Set.Ico 0 (0 + Real.log p))) (Set.Ioc (Real.log h) (Real.log h + β₀))
        ≤ volume (Set.Ioc (Real.log h) (Real.log h + β₀)) := Measure.restrict_apply_le _ _
      _ = ENNReal.ofReal β₀ := by rw [Real.volume_Ioc]; ring_nf
  have h1 : logMeasure p (Set.Ioc h (h * Real.exp β₀)) ≤ ENNReal.ofReal β₀ := (measure_mono hsub).trans hmapImpl
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal hβ h1

theorem measureBound_6 (p : ℕ) [Fact p.Prime] (hh : 0 < h) (hβ₀ : β₀ ≤ 1 / 100) :
    (logMeasure p).real (Set.Ioc h (h * Real.exp β₀)) ≤ 1 / 100 := by
  rcases le_or_gt 0 β₀ with hβ | hβ
  · exact (measureBound_5 p hh hβ).trans hβ₀
  · have hW : Set.Ioc h (h * Real.exp β₀) = ∅ := by
      refine Set.Ioc_eq_empty fun hlt => ?_
      have : Real.exp β₀ < 1 := (Real.exp_lt_exp.2 hβ).trans_eq Real.exp_zero
      nlinarith
    rw [hW]
    simp

theorem sumMemRange_3 (hIcoInclusion : ∀ t, ArtinLSeriesCondition_3 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (derivationAlgebraicClosure : η ≤ 1 / D) (p n : ℕ) [Fact p.Prime] (hknImpl : k ≤ n) :
    ∑ α ∈ Finset.range D, ZeroFreeHalfPlane.Cone.finrankZMod p n (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α)
        (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n)) h η) ≤
      4 * k ∧
    ∀ α, ArtinLSeriesCondition_3 β₀ η k (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n) := by
  refine ⟨?_, fun α => HbEqJTheory.rangeFilterSlice_2 f hIcoInclusion hβ₀ hh hη hr hk β i hD derivationAlgebraicClosure n hknImpl α⟩
  classical
  have hIooIdentity : MeasurableSet (ArithmeticProofFramework.PrimePowerModules.windowRange p) := by unfold ArithmeticProofFramework.PrimePowerModules.windowRange; exact measurableSet_Ioo
  let F : ℕ → ℕ → ℝ → ℝ := fun α j μ =>
    ((ZeroFreeHalfPlane.aevalEqRange p ((slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) j) μ : ℝ) -
      (ZeroFreeHalfPlane.aevalEqRange p (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n)) h η j) μ : ℝ)) ^ 2
  have hCutEqMin : ∀ (g : ℝ → ℝ≥0) (μ : ℝ), (ZeroFreeHalfPlane.aevalEqRange p g μ : ℝ) = if μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p then (g μ : ℝ) else 0 := by
    intro g μ
    by_cases hμ : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p <;> simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator, hμ]
  have hF1Impl : ∀ α j μ, 0 ≤ F α j μ ∧ F α j μ ≤ 1 := by
    intro α j μ
    have ha := sliceLeOne D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α j μ
    have hb := matrixLeOne_7 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n) h η j μ
    have ha0 : (0 : ℝ) ≤ ((slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) j μ : ℝ) := NNReal.coe_nonneg _
    have hb0Impl : (0 : ℝ) ≤ (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) := NNReal.coe_nonneg _
    refine ⟨sq_nonneg _, ?_⟩
    simp only [F, hCutEqMin]
    split_ifs <;> nlinarith
  have hMeasurableEqBy_7 : ∀ α j, Measurable (F α j) := by
    intro α j
    have h1 := ((measurableSlice (h := h) (η := η) f β i D (64 * k) α j).indicator hIooIdentity)
    have h2 := ((measurableMatrix_3 (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n)) h η j).indicator hIooIdentity)
    exact ((measurable_coe_nnreal_real.comp h1).sub (measurable_coe_nnreal_real.comp h2)).pow_const 2
  have hIsIntegralEqBy_15 : ∀ α j, Integrable (F α j) (logMeasure p) := fun α j =>
    Integrable.mono' (integrable_const (1 : ℝ)) (hMeasurableEqBy_7 α j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hF1Impl α j μ).1]; exact (hF1Impl α j μ).2)
  have hptImpl : ∀ j, j < n → ∀ μ, ∑ α ∈ Finset.range D, F α j μ ≤
      2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
    intro j hj μ
    refine le_trans (Finset.sum_le_sum fun α _ => ?_) (HbEqJTheory.sumMemRange_8 f hIcoInclusion hβ₀ hh hη hr hk β i hD derivationAlgebraicClosure n hknImpl hj μ)
    simp only [F, hCutEqMin]
    split_ifs
    · exact le_rfl
    · simp only [sub_zero, zero_pow two_ne_zero]; exact sq_nonneg _
  have hW := measureBound_6 (h := h) (β₀ := β₀) p hh hβ₀
  have hNumberField : ∀ j, j < n → ∫ μ, (∑ α ∈ Finset.range D, F α j μ) ∂logMeasure p ≤
      (if j < k then 1 else 0) * (2 / 100) := by
    intro j hj
    have hg : (fun μ => 2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then (1 : ℝ) else 0)) =
        if j < k then (Set.Ioc h (h * Real.exp β₀)).indicator (fun _ => (2 : ℝ)) else 0 := by
      funext μ
      by_cases hjk : j < k <;> by_cases hμ : μ ∈ Set.Ioc h (h * Real.exp β₀) <;> simp [hjk, hμ, Set.indicator]
    have hContinuousIdentity_2 : Integrable (fun μ => 2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then (1 : ℝ) else 0))
        (logMeasure p) := by
      rw [hg]
      split_ifs
      · exact (integrable_const (2 : ℝ)).indicator measurableSet_Ioc
      · exact integrable_zero _ _ _
    refine (integral_mono (integrable_finset_sum _ fun α _ => hIsIntegralEqBy_15 α j) hContinuousIdentity_2 (hptImpl j hj)).trans ?_
    rw [hg]
    split_ifs
    · rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
      nlinarith
    · simp
  calc ∑ α ∈ Finset.range D, ZeroFreeHalfPlane.Cone.finrankZMod p n (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α)
          (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n)) h η)
        = ∑ j ∈ Finset.range n, ∫ μ, (∑ α ∈ Finset.range D, F α j μ) ∂logMeasure p := by
          simp only [ZeroFreeHalfPlane.Cone.finrankZMod]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finset_sum _ fun α _ => hIsIntegralEqBy_15 α j]
          rfl
      _ ≤ ∑ j ∈ Finset.range n, (if j < k then 1 else 0) * (2 / 100 : ℝ) :=
          Finset.sum_le_sum fun j hj => hNumberField j (Finset.mem_range.1 hj)
      _ = ((Finset.range n).filter (· < k)).card * (2 / 100 : ℝ) := by
          rw [← Finset.sum_mul, Finset.sum_boole]
      _ ≤ k * (2 / 100 : ℝ) := by
          gcongr
          exact (Finset.card_le_card (t := Finset.range k) fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2).trans (Finset.card_range k).le
      _ ≤ 4 * k := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith

theorem expIdentity_262 (hh : 0 < h) (t : ℝ) : (h * Real.exp β₀ - h) * (t * 2 / h) = t * (2 * (Real.exp β₀ - 1)) := by
  field_simp

theorem sumMemRange_9 (hIcoInclusion : ∀ t, ArtinLSeriesCondition_3 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (derivationAlgebraicClosure : η ≤ 1 / D) (n : ℕ) (hknImpl : k ≤ n) :
    ∑ α ∈ Finset.range D, rangeIoc (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h β₀ n ≤
      ∑ α ∈ Finset.range D,
        MatrixInProof.wt (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n)) η n 0
          (artinLSeries_8 β₀ η) + 4 * k := by
  classical
  have hValueNonneg_64 : ∀ α, 0 ≤ MatrixInProof.wt (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n)) η n 0 (artinLSeries_8 β₀ η) := by
    intro α
    unfold MatrixInProof.wt
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k' _ => mul_nonneg (NNReal.coe_nonneg _) ?_
    have : Real.exp (k' * η) ≤ Real.exp ((k' + 1) * η) := Real.exp_le_exp.2 (by nlinarith)
    linarith
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rcases le_or_gt β₀ 0 with hβ | hβ
  · have hW : Set.Ioc h (h * Real.exp β₀) = ∅ := by
      refine Set.Ioc_eq_empty fun hlt => ?_
      have : Real.exp β₀ ≤ 1 := (Real.exp_le_exp.2 hβ).trans_eq Real.exp_zero
      nlinarith
    have h0 : ∀ α, rangeIoc (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h β₀ n = 0 := fun α => by simp [rangeIoc, hW]
    simp only [h0, Finset.sum_const_zero]
    have := Finset.sum_nonneg fun α (_ : α ∈ Finset.range D) => hValueNonneg_64 α
    linarith
  have hst : ∀ α, rangeIoc (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n)) h η) h β₀ n =
      MatrixInProof.wt (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n)) η n 0 (artinLSeries_8 β₀ η) := fun α =>
    rangeIocEqMatrix _ hh hη hβ n fun j k' hNeInProof => by
      refine (HbEqJTheory.rangeFilterSlice_2 f hIcoInclusion hβ₀ hh hη hr hk β i hD derivationAlgebraicClosure n hknImpl α).2 k' fun h0 => hNeInProof ?_
      simp [MatrixInProof.matrixInProof_42, h0]
  simp only [← hst]
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hbdImpl : ∀ g : ℝ → ℝ≥0, Measurable g → (∀ μ, (g μ : ℝ) ≤ 1) →
      Integrable (fun μ => (g μ : ℝ) / h) (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := by
    intro g hg hg1
    refine Integrable.mono' (integrable_const (1 / h)) ((measurable_coe_nnreal_real.comp hg).div_const h).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) hh.le)]
    exact div_le_div_of_nonneg_right (hg1 μ) hh.le
  have hia : ∀ α j, Integrable (fun μ => ((slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) j μ : ℝ) / h) (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := fun α j =>
    hbdImpl _ (measurableSlice (h := h) (η := η) f β i D (64 * k) α j) (sliceLeOne _ _ _ α j)
  have hib : ∀ α j, Integrable (fun μ => (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)
      (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := fun α j =>
    hbdImpl _ (measurableMatrix_3 _ h η j) (matrixLeOne_7 _ h η j)
  have hvol : volume.real (Set.Ioc h (h * Real.exp β₀)) = h * Real.exp β₀ - h :=
    Real.volume_real_Ioc_of_le (le_mul_of_one_le_right hh.le (Real.one_le_exp hβ.le))
  have hjb : ∀ j, j < n → ∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, ((slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) j μ : ℝ) / h) ≤
      (∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)) +
        (if j < k then 1 else 0) * (2 * (Real.exp β₀ - 1)) := by
    intro j hjn
    have hc : Integrable (fun _ : ℝ => (if j < k then (1 : ℝ) else 0) * 2 / h) (volume.restrict (Set.Ioc h (h * Real.exp β₀))) :=
      integrable_const _
    calc ∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, ((slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) j μ : ℝ) / h)
        ≤ ∫ μ in Set.Ioc h (h * Real.exp β₀), ((∑ α ∈ Finset.range D,
            (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h) + (if j < k then (1 : ℝ) else 0) * 2 / h) := by
          refine integral_mono (integrable_finset_sum _ fun α _ => hia α j)
            ((integrable_finset_sum _ fun α _ => hib α j).add hc) fun μ => ?_
          have hptImpl := HbEqJTheory.infinitePlaceLeLogHeight f hIcoInclusion hβ₀ hh hη hr hk β i hD derivationAlgebraicClosure n hknImpl hjn μ
          have hind : 2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then (1 : ℝ) else 0) ≤ (if j < k then (1 : ℝ) else 0) * 2 := by
            by_cases h1 : j < k
            · by_cases h2 : μ ∈ Set.Ioc h (h * Real.exp β₀) <;> simp [h1, h2]
            · simp [h1]
          simp only [← Finset.sum_div]
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hh.le
      _ = (∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D,
            (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)) +
            (if j < k then 1 else 0) * (2 * (Real.exp β₀ - 1)) := by
          rw [integral_add (integrable_finset_sum _ fun α _ => hib α j) hc, setIntegral_const, hvol, smul_eq_mul]
          rw [expIdentity_262 hh]
  have hExpIdentity_2 : Real.exp β₀ ≤ 3 := by
    have := Real.exp_one_lt_d9
    have h1 : Real.exp β₀ ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    linarith
  have he1 : 1 ≤ Real.exp β₀ := Real.one_le_exp hβ.le
  calc ∑ α ∈ Finset.range D, rangeIoc (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h β₀ n
      = ∑ j ∈ Finset.range n, ∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, ((slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) j μ : ℝ) / h) := by
        simp only [rangeIoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finset_sum _ fun α _ => hia α j]
    _ ≤ ∑ j ∈ Finset.range n, ((∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D,
          (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)) +
          (if j < k then 1 else 0) * (2 * (Real.exp β₀ - 1))) :=
        Finset.sum_le_sum fun j hj => hjb j (Finset.mem_range.1 hj)
    _ = ∑ α ∈ Finset.range D, rangeIoc (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n)) h η) h β₀ n +
          ((Finset.range n).filter (· < k)).card * (2 * (Real.exp β₀ - 1)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole]
        congr 1
        simp only [rangeIoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finset_sum _ fun α _ => hib α j]
    _ ≤ ∑ α ∈ Finset.range D, rangeIoc (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n)) h η) h β₀ n + 4 * k := by
        have hcard : (((Finset.range n).filter (· < k)).card : ℝ) ≤ k := by
          exact_mod_cast (Finset.card_le_card (t := Finset.range k) fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2).trans (Finset.card_range k).le
        have hc0 : (0 : ℝ) ≤ 2 * (Real.exp β₀ - 1) := by linarith
        have : (((Finset.range n).filter (· < k)).card : ℝ) * (2 * (Real.exp β₀ - 1)) ≤ k * 4 :=
          mul_le_mul hcard (by linarith) hc0 hk0Impl
        linarith

end SignTypeValCondition

end ArtinLSeries.GaloisConjugateShifts
