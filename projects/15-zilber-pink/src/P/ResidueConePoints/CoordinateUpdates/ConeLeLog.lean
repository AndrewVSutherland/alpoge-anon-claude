module

public import P.ResidueConePoints.ProjectiveLinePoints.RangeIoi
public import P.LogMeasureWeights.ConePointAverages.ToNNReal
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ExpAddCircle
import P.PrimeDigitModels.WeightApproximation.HUIoo

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.IntegralsIooSubsetIcoSelfTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

section MeasurableConditionCardCondition

variable {p : ℕ} [Fact p.Prime] {n k : ℕ} {lo hi : ℝ} {a c : ℕ → ℝ → ℝ≥0}

theorem coneEqMul (hk : 0 < k) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hMatrixBound : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)
    (m : ℕ) (μ : ℝ) :
    (Cone.toNNRealInProof_6 k a c m μ : ℝ) + c m μ ≤ a m μ ∧ (Cone.toNNRealInProof_6 k a c m μ : ℝ) ≤ hi / k ∧
      (Cone.toNNRealInProof_6 k a c m μ : ℝ) * ((a m μ : ℝ) - c m μ) = μ / k * ((a m μ : ℝ) - c m μ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hhi : 0 ≤ hi / k := div_nonneg (hlo.le.trans hlh) hk'.le
  by_cases h : a m μ = c m μ
  · exact ⟨by simp [Cone.toNNRealInProof_6, h], by simpa [Cone.toNNRealInProof_6, h] using hhi, by simp [Cone.toNNRealInProof_6, h]⟩
  · have hd : (a m μ : ℝ) - c m μ ≠ 0 := by
      intro h0
      exact h (NNReal.coe_injective (by linarith))
    obtain ⟨⟨hMemFilterDistinct, formHeightInProof_9⟩, h2, -⟩ := hMatrixBound m μ hd
    have hμ : 0 < μ := hlo.trans_le hMemFilterDistinct
    have ht : (Cone.toNNRealInProof_6 k a c m μ : ℝ) = μ / k := by
      simp only [Cone.toNNRealInProof_6, h, ite_false, NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
    rw [ht]
    refine ⟨?_, div_le_div_of_nonneg_right formHeightInProof_9 hk'.le, rfl⟩
    have : μ / k ≤ 2 * μ / k := div_le_div_of_nonneg_right (by linarith) hk'.le
    linarith

theorem coneBound_2 (hk : 0 < k) (hlo : 0 < lo) (hlh : lo ≤ hi) (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    (hac : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
    (hMatrixBound : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) :
    MeasurableCondition n (a - Cone.toNNRealInProof_6 k a c) ∧ MeasurableCondition n (c + Cone.toNNRealInProof_6 k a c) := by
  have htc : ∀ m μ, Cone.toNNRealInProof_6 k a c m μ + c m μ ≤ a m μ := fun m μ => by
    have := (coneEqMul hk hlo hlh hMatrixBound m μ).1
    exact_mod_cast this
  have htsImpl : ∀ m, Measurable (Cone.toNNRealInProof_6 k a c m) := fun m => by
    unfold Cone.toNNRealInProof_6
    exact Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const
      (measurable_real_toNNReal.div_const _)
  have hzeroImpl : ∀ m, n ≤ m → Cone.toNNRealInProof_6 k a c m = 0 := fun m hm => by
    funext μ
    simp [Cone.toNNRealInProof_6, ha.2.2.2 m hm, hc.2.2.2 m hm]
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨⟨fun m => (ha.1 m).sub (htsImpl m), ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    ⟨fun m => (hc.1 m).add (htsImpl m), ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩⟩
  · exact (tsub_le_self).trans (hB m μ)
  · simp only [Pi.sub_apply]
    calc a (m + 1) μ - Cone.toNNRealInProof_6 k a c (m + 1) μ ≤ a (m + 1) μ := tsub_le_self
      _ ≤ c m μ := (hac m μ).2
      _ ≤ a m μ - Cone.toNNRealInProof_6 k a c m μ := le_tsub_of_add_le_left (htc m μ)
  · funext μ
    simp [ha.2.2.2 m hm, hzeroImpl m hm]
  · simp only [Pi.add_apply]
    rw [add_comm]
    exact (htc m μ).trans (hB m μ)
  · simp only [Pi.add_apply]
    calc c (m + 1) μ + Cone.toNNRealInProof_6 k a c (m + 1) μ ≤ a (m + 1) μ := by rw [add_comm]; exact htc (m + 1) μ
      _ ≤ c m μ := (hac m μ).2
      _ ≤ c m μ + Cone.toNNRealInProof_6 k a c m μ := le_self_add
  · funext μ
    simp [hc.2.2.2 m hm, hzeroImpl m hm]

end MeasurableConditionCardCondition


section Integrals

open MeasureTheory

private theorem measureEqIco_4 {p : ℕ} (g : ℝ → ℝ) :
    ∫ μ, g μ ∂ ResidueGeometry.logMeasure p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
  have hm : ResidueGeometry.logMeasure p = (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
  rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
    (measurable_real_toNNReal.comp measurable_inv)]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 ≤ μ⁻¹ := inv_nonneg.2 (zero_le_one.trans hμ.1)
  simp [NNReal.smul_def, Real.coe_toNNReal _ hμ0]

private theorem integrableMeasure_3 {p : ℕ} {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (h : ∀ μ, |f μ| ≤ C) : Integrable f (ResidueGeometry.logMeasure p) := by
  have := ArithmeticProofFramework.PrimePowerModules.SubalgebraEndIdemSupportIdentityData_3.instIsFiniteMeasureMeasure (p := p)
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun μ => by simpa [Real.norm_eq_abs] using h μ)

private theorem integrableGtIndicator {p : ℕ} {I : Set ℝ} (hI : MeasurableSet I) {h : ℝ → ℝ≥0}
    (hh : Measurable h) {B : ℝ≥0} (hB : ∀ μ, h μ ≤ B) :
    Integrable (fun μ => ((I.indicator h μ : ℝ≥0) : ℝ) * (I.indicator h μ)) (ResidueGeometry.logMeasure p) := by
  have hm : Measurable (I.indicator h) := hh.indicator hI
  refine integrableMeasure_3 (hm.coe_nnreal_real.mul hm.coe_nnreal_real) (B * B) fun μ => ?_
  have h1 : I.indicator h μ ≤ B := by
    by_cases hμ : μ ∈ I
    · rw [Set.indicator_of_mem hμ]; exact hB μ
    · rw [Set.indicator_of_notMem hμ]; exact bot_le
  have h2 : ((I.indicator h μ : ℝ≥0) : ℝ) ≤ B := by exact_mod_cast h1
  have h0 := (I.indicator h μ).2
  have hB0 := B.2
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

end Integrals

section MeasurableConditionCardCondition

variable {p : ℕ} [Fact p.Prime] {n k : ℕ} {lo hi : ℝ} {a c : ℕ → ℝ → ℝ≥0}

open MeasureTheory

private theorem measurePrimeBound_5 (hIooIdentity : ArithmeticProofFramework.PrimePowerModules.windowRange p = Set.Ioo 1 (p : ℝ)) (hk : 0 < k)
    {f g t : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) (ht : Measurable t) {B : ℝ≥0}
    (hfB : ∀ μ, f μ ≤ B) (htf : ∀ μ, (t μ : ℝ) + g μ ≤ f μ)
    (htd : ∀ μ, (t μ : ℝ) * ((f μ : ℝ) - g μ) = μ / k * ((f μ : ℝ) - g μ)) :
    ArithmeticProofFramework.PrimePowerModules.weightInner p (ZeroFreeHalfPlane.aevalEqRange p f) (ZeroFreeHalfPlane.aevalEqRange p f) + ArithmeticProofFramework.PrimePowerModules.weightInner p (ZeroFreeHalfPlane.aevalEqRange p g) (ZeroFreeHalfPlane.aevalEqRange p g) -
        2 / k * ∫ μ in ArithmeticProofFramework.PrimePowerModules.windowRange p, ((f μ : ℝ) - g μ) ≤
      ArithmeticProofFramework.PrimePowerModules.weightInner p (ZeroFreeHalfPlane.aevalEqRange p (f - t)) (ZeroFreeHalfPlane.aevalEqRange p (f - t)) +
        ArithmeticProofFramework.PrimePowerModules.weightInner p (ZeroFreeHalfPlane.aevalEqRange p (g + t)) (ZeroFreeHalfPlane.aevalEqRange p (g + t)) := by
  set I : Set ℝ := Set.Ioo 1 (p : ℝ) with hI
  have hIm : MeasurableSet I := measurableSet_Ioo
  have hCutEqMin : ∀ h : ℝ → ℝ≥0, ZeroFreeHalfPlane.aevalEqRange p h = I.indicator h := fun h => by simp only [ZeroFreeHalfPlane.aevalEqRange, hIooIdentity, hI]
  have htle : ∀ μ, t μ ≤ f μ := fun μ => by
    have := htf μ; have := (g μ).2; exact_mod_cast (by linarith : (t μ : ℝ) ≤ f μ)
  have hgleImpl : ∀ μ, g μ ≤ f μ := fun μ => by
    have := htf μ; have := (t μ).2; exact_mod_cast (by linarith : (g μ : ℝ) ≤ f μ)
  set q : ℝ → ℝ := I.indicator fun μ => (t μ : ℝ) * ((f μ : ℝ) - g μ) with hq
  have hMeasureEqIntegral : ∫ μ, q μ ∂ ResidueGeometry.logMeasure p = 1 / k * ∫ μ in ArithmeticProofFramework.PrimePowerModules.windowRange p, ((f μ : ℝ) - g μ) := by
    rw [measureEqIco_4, hIooIdentity, ← integral_const_mul]
    have h1 : ∀ μ ∈ Set.Ico (1 : ℝ) p, μ⁻¹ * q μ = I.indicator (fun μ => 1 / k * ((f μ : ℝ) - g μ)) μ := by
      intro μ hμ
      have hμ0 : μ ≠ 0 := (lt_of_lt_of_le zero_lt_one hμ.1).ne'
      by_cases hMvPolynomialIdentity_16 : μ ∈ I
      · rw [hq, Set.indicator_of_mem hMvPolynomialIdentity_16, Set.indicator_of_mem hMvPolynomialIdentity_16, htd μ]
        field_simp
      · rw [hq, Set.indicator_of_notMem hMvPolynomialIdentity_16, Set.indicator_of_notMem hMvPolynomialIdentity_16, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ico h1, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.2 Set.Ioo_subset_Ico_self]
  have iq : Integrable q (ResidueGeometry.logMeasure p) := by
    refine integrableMeasure_3 ((ht.coe_nnreal_real.mul
      (hf.coe_nnreal_real.sub hg.coe_nnreal_real)).indicator hIm) (B * B) fun μ => ?_
    by_cases hμ : μ ∈ I
    · simp only [hq, Set.indicator_of_mem hμ]
      have h1 : (t μ : ℝ) ≤ B := by exact_mod_cast (htle μ).trans (hfB μ)
      have h2 : (f μ : ℝ) ≤ B := by exact_mod_cast hfB μ
      have h3 : (g μ : ℝ) ≤ f μ := by exact_mod_cast hgleImpl μ
      have h4 := (t μ).2
      have h5 := (g μ).2
      have hB0 := B.2
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    · simp only [hq, Set.indicator_of_notMem hμ, abs_zero]; positivity
  have fractionRingMvPolynomial_13 := integrableGtIndicator (p := p) hIm hf hfB
  have hProdMemIdentity := integrableGtIndicator (p := p) hIm hg fun μ => (hgleImpl μ).trans (hfB μ)
  have hTsubLeSelfIdentity := integrableGtIndicator (p := p) hIm (hf.sub ht) fun μ => tsub_le_self.trans (hfB μ)
  have hIndicator_2 := integrableGtIndicator (p := p) hIm (hg.add ht) (B := B) fun μ => by
    have := htf μ
    have h2 : ((g μ + t μ : ℝ≥0) : ℝ) ≤ f μ := by push_cast; linarith
    exact (by exact_mod_cast h2 : g μ + t μ ≤ f μ).trans (hfB μ)
  have e1 : 2 / (k : ℝ) * ∫ μ in ArithmeticProofFramework.PrimePowerModules.windowRange p, ((f μ : ℝ) - g μ) = 2 * ∫ μ, q μ ∂ ResidueGeometry.logMeasure p := by
    rw [hMeasureEqIntegral]; ring
  have hsub := integral_sub (μ := ResidueGeometry.logMeasure p)
    (f := fun μ => ((I.indicator f μ : ℝ≥0) : ℝ) * (I.indicator f μ) + ((I.indicator g μ : ℝ≥0) : ℝ) * (I.indicator g μ))
    (g := fun μ => 2 * q μ) (fractionRingMvPolynomial_13.add hProdMemIdentity) (iq.const_mul 2)
  have haddImpl := integral_add (μ := ResidueGeometry.logMeasure p)
    (f := fun μ => ((I.indicator f μ : ℝ≥0) : ℝ) * (I.indicator f μ))
    (g := fun μ => ((I.indicator g μ : ℝ≥0) : ℝ) * (I.indicator g μ)) fractionRingMvPolynomial_13 hProdMemIdentity
  have hIntegralAddIdentity := integral_add (μ := ResidueGeometry.logMeasure p)
    (f := fun μ => ((I.indicator (f - t) μ : ℝ≥0) : ℝ) * (I.indicator (f - t) μ))
    (g := fun μ => ((I.indicator (g + t) μ : ℝ≥0) : ℝ) * (I.indicator (g + t) μ)) hTsubLeSelfIdentity hIndicator_2
  have hc2Impl := integral_const_mul (μ := ResidueGeometry.logMeasure p) (2 : ℝ) q
  have hmono := integral_mono (μ := ResidueGeometry.logMeasure p)
    (f := fun μ => ((I.indicator f μ : ℝ≥0) : ℝ) * (I.indicator f μ) +
      ((I.indicator g μ : ℝ≥0) : ℝ) * (I.indicator g μ) - 2 * q μ)
    (g := fun μ => ((I.indicator (f - t) μ : ℝ≥0) : ℝ) * (I.indicator (f - t) μ) +
      ((I.indicator (g + t) μ : ℝ≥0) : ℝ) * (I.indicator (g + t) μ))
    ((fractionRingMvPolynomial_13.add hProdMemIdentity).sub (iq.const_mul 2)) (hTsubLeSelfIdentity.add hIndicator_2) (fun μ => ?_)
  · unfold ArithmeticProofFramework.PrimePowerModules.weightInner
    simp only [hCutEqMin]
    rw [e1]
    linarith
  dsimp only
  by_cases hμ : μ ∈ I
  · rw [hq]
    simp only [Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
    rw [NNReal.coe_sub (htle μ), NNReal.coe_add]
    nlinarith [sq_nonneg (t μ : ℝ)]
  · rw [hq]
    simp [Set.indicator_of_notMem hμ]

theorem coneBound (hW : IooCondition) (hk : 0 < k) (hlo : 0 < lo) (ha : MeasurableCondition n a)
    (hc : MeasurableCondition n c) (hac : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
    (hMatrixBound : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) :
    Cone.cardEqT p n a a + Cone.cardEqT p n c c - 2 / k * rangeInProof_6 p n a c ≤
      Cone.cardEqT p n (a - Cone.toNNRealInProof_6 k a c) (a - Cone.toNNRealInProof_6 k a c) +
        Cone.cardEqT p n (c + Cone.toNNRealInProof_6 k a c) (c + Cone.toNNRealInProof_6 k a c) := by
  obtain ⟨B, hB⟩ := ha.2.1
  have hkInProof : (0 : ℝ) < k := by exact_mod_cast hk
  have hPiFinsetDifferentiableOn : ∀ m μ, (Cone.toNNRealInProof_6 k a c m μ : ℝ) + c m μ ≤ a m μ ∧
      (Cone.toNNRealInProof_6 k a c m μ : ℝ) * ((a m μ : ℝ) - c m μ) = μ / k * ((a m μ : ℝ) - c m μ) := by
    intro m μ
    by_cases he : a m μ = c m μ
    · have heImpl : (a m μ : ℝ) - c m μ = 0 := by rw [he]; ring
      have ht0Impl : Cone.toNNRealInProof_6 k a c m μ = 0 :=  by simp [Cone.toNNRealInProof_6, he]
      rw [ht0Impl, heImpl, NNReal.coe_zero, zero_add, mul_zero, mul_zero]
      exact ⟨by exact_mod_cast (hac m μ).1, rfl⟩
    · have hNeInProof : (a m μ : ℝ) - c m μ ≠ 0 := fun h0 => he (NNReal.coe_injective (by linarith))
      obtain ⟨⟨hMemFilterDistinct, -⟩, h2, -⟩ := hMatrixBound m μ hNeInProof
      have hμ : 0 < μ := lt_of_lt_of_le hlo hMemFilterDistinct
      have ht : (Cone.toNNRealInProof_6 k a c m μ : ℝ) = μ / k := by
        have ht1Impl : Cone.toNNRealInProof_6 k a c m μ = μ.toNNReal / k := by simp [Cone.toNNRealInProof_6, he]
        rw [ht1Impl, NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
      rw [ht]
      refine ⟨?_, rfl⟩
      have : μ / k ≤ 2 * μ / k := div_le_div_of_nonneg_right (by linarith) hkInProof.le
      linarith
  have hmeas : ∀ m, Measurable (Cone.toNNRealInProof_6 k a c m) := fun m =>
    Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const
      (measurable_real_toNNReal.div_const _)
  unfold Cone.cardEqT rangeInProof_6
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => measurePrimeBound_5 (hW.1 p) hk (ha.1 m) (hc.1 m) (hmeas m) (hB m)
    (fun μ => (hPiFinsetDifferentiableOn m μ).1) (fun μ => (hPiFinsetDifferentiableOn m μ).2)

end MeasurableConditionCardCondition


private theorem measureEqENNReal_2 {p : ℕ} [Fact p.Prime] : (logMeasure p).real Set.univ = Real.log p := by
  have h1 : (logMeasure p).real Set.univ = ((logMeasure p).map Real.log).real Set.univ := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
  have differentiableOnEqExp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [h1, DisjointLeftFactTheory.measureEqVolume, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico, zero_add, sub_zero,
    ENNReal.toReal_ofReal differentiableOnEqExp]

theorem coneLeLog {p n : ℕ} [Fact p.Prime] {f g : ℕ → ℝ → ℝ≥0} {C : ℝ}
    (h : ∀ m μ, |(f m μ : ℝ) - g m μ| ≤ C) :
    Cone.finrankZMod p n f g ≤ n * (C ^ 2 * Real.log p) := by
  have := ArithmeticProofFramework.PrimePowerModules.SubalgebraEndIdemSupportIdentityData_3.instIsFiniteMeasureMeasure (p := p)
  have hi : ∀ i, PrimePowerModules.hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p (f i)) (ZeroFreeHalfPlane.aevalEqRange p (g i)) ≤ C ^ 2 * Real.log p := by
    intro i
    have hc : ∫ _μ, (C ^ 2) ∂logMeasure p = C ^ 2 * Real.log p := by
      simp only [MeasureTheory.integral_const, smul_eq_mul, measureEqENNReal_2]
      ring
    rw [← hc]
    refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
      (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
    have hb : |(ZeroFreeHalfPlane.aevalEqRange p (f i) μ : ℝ) - ZeroFreeHalfPlane.aevalEqRange p (g i) μ| ≤ C := by
      by_cases hμ : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p
      · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
        exact h i μ
      · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, sub_self, abs_zero, NNReal.coe_zero]
        exact (abs_nonneg _).trans (h i μ)
    dsimp only
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  calc Cone.finrankZMod p n f g ≤ ∑ _i ∈ Finset.range n, C ^ 2 * Real.log p := Finset.sum_le_sum fun i _ => hi i
    _ = n * (C ^ 2 * Real.log p) := by simp

end ZeroFreeHalfPlane.IntegralsIooSubsetIcoSelfTheory
