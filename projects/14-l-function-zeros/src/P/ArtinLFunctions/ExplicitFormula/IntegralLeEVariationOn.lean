module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

@[expose] public section

namespace ArtinLSeries.LocallyBoundedVariationOnAbsSubLeTheory

theorem integralLeEVariationOn {T h : ℝ} (hh : 0 < h) (hhT : h ≤ T) {F : ℝ → ℝ}
    (hm : Measurable F) (hbv : BoundedVariationOn F (Set.Icc 0 T)) :
    ∫ v in h..T, |F v - F (v - h)| ≤ h * (eVariationOn F (Set.Icc 0 T)).toReal := by
  set s := Set.Icc (0 : ℝ) T with hs
  have hT : 0 ≤ T := hh.le.trans hhT
  have hl : LocallyBoundedVariationOn F s := hbv.locallyBoundedVariationOn
  have h0 : (0 : ℝ) ∈ s := ⟨le_rfl, hT⟩
  have hhs : h ∈ s := ⟨hh.le, hhT⟩
  have hTs : T ∈ s := ⟨hT, le_rfl⟩
  have intermediateFieldInProof_131 : T - h ∈ s := ⟨by linarith, by linarith⟩
  set V : ℝ → ℝ := variationOnFromTo F s 0 with hV
  have hMonotoneOnEqVariationOnFromTo : MonotoneOn V s := variationOnFromTo.monotoneOn hl h0
  have hIntervalIntegrableIdentity_2 : ∀ a b, a ∈ s → b ∈ s → IntervalIntegrable V MeasureTheory.volume a b :=
    fun a b ha hb => (hMonotoneOnEqVariationOnFromTo.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hIntervalIntegrableEqBy_4 : IntervalIntegrable (fun v => V (v - h)) MeasureTheory.volume h T := by
    apply MonotoneOn.intervalIntegrable
    intro x hx y hy hxy
    rw [Set.uIcc_of_le hhT] at hx hy
    exact hMonotoneOnEqVariationOnFromTo ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (by linarith)
  have hptImpl : ∀ v ∈ Set.Icc h T, |F v - F (v - h)| ≤ V v - V (v - h) := fun v hvImpl =>
    variationOnFromTo.abs_sub_le_sub_of_le hl h0 ⟨by linarith [hvImpl.1], by linarith [hvImpl.2]⟩
      ⟨by linarith [hvImpl.1], hvImpl.2⟩ (by linarith)
  have hD : IntervalIntegrable (fun v => V v - V (v - h)) MeasureTheory.volume h T :=
    (hIntervalIntegrableIdentity_2 h T hhs hTs).sub hIntervalIntegrableEqBy_4
  have hIntervalIntegrableEqBy : IntervalIntegrable (fun v => |F v - F (v - h)|) MeasureTheory.volume h T := by
    refine hD.mono_fun (by fun_prop : Measurable fun v => |F v - F (v - h)|).aestronglyMeasurable ?_
    rw [Set.uIoc_of_le hhT]
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun v hvImpl => ?_)
    simp only [Real.norm_eq_abs, abs_abs]
    exact (hptImpl v ⟨hvImpl.1.le, hvImpl.2⟩).trans (le_abs_self _)
  have hshift : ∫ v in h..T, V (v - h) = ∫ v in (0 : ℝ)..(T - h), V v := by
    have e := intervalIntegral.integral_comp_sub_right (f := V) (a := h) (b := T) h
    simpa only [sub_self] using e
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hIntervalIntegrableIdentity_2 0 h h0 hhs) (hIntervalIntegrableIdentity_2 h T hhs hTs)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hIntervalIntegrableIdentity_2 0 (T - h) h0 intermediateFieldInProof_131)
    (hIntervalIntegrableIdentity_2 (T - h) T intermediateFieldInProof_131 hTs)
  have hupImpl : ∫ v in (T - h)..T, V v ≤ h * V T := by
    have hc := intervalIntegral.integral_mono_on (by linarith) (hIntervalIntegrableIdentity_2 (T - h) T intermediateFieldInProof_131 hTs)
      (intervalIntegrable_const (c := V T)) (fun x hx => hMonotoneOnEqVariationOnFromTo ⟨by linarith [hx.1], hx.2⟩ hTs hx.2)
    simpa using hc
  have hlowImpl : 0 ≤ ∫ v in (0 : ℝ)..h, V v :=
    intervalIntegral.integral_nonneg hh.le (fun x hx => variationOnFromTo.nonneg_of_le F s hx.1)
  have hNormLeT_2 : V T = (eVariationOn F s).toReal := by
    rw [hV, variationOnFromTo.eq_of_le F s hT, hs, Set.inter_self]
  have hmainImpl := intervalIntegral.integral_mono_on hhT hIntervalIntegrableEqBy hD hptImpl
  rw [intervalIntegral.integral_sub (hIntervalIntegrableIdentity_2 h T hhs hTs) hIntervalIntegrableEqBy_4, hshift] at hmainImpl
  rw [← hNormLeT_2]
  linarith

end ArtinLSeries.LocallyBoundedVariationOnAbsSubLeTheory
