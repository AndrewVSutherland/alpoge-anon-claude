module
public import P.GaloisPrimeEstimates.ExponentialGrids.IcoLeExp
public import P.GaloisPrimeEstimates.BumpProfiles.NeZeroAlgebraMapCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.HcposHceilTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem measureLeENNReal (p : ℕ) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    ArithmeticProofFramework.ResidueGeometry.logMeasure p (Set.Icc A B) ≤ ENNReal.ofReal (Real.log (B / A)) := by
  unfold ArithmeticProofFramework.ResidueGeometry.logMeasure
  rw [withDensity_apply _ measurableSet_Icc]
  have hint : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Icc A B) volume := by
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hA hx.1).ne'
  calc ∫⁻ x in Set.Icc A B, ENNReal.ofReal x⁻¹ ∂(volume.restrict (Set.Ico (1 : ℝ) p))
      ≤ ∫⁻ x in Set.Icc A B, ENNReal.ofReal x⁻¹ ∂volume := by
        apply lintegral_mono' _ le_rfl
        rw [Measure.restrict_restrict measurableSet_Icc]
        exact Measure.restrict_mono Set.inter_subset_left le_rfl
    _ = ENNReal.ofReal (∫ x in Set.Icc A B, x⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint]
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact inv_nonneg.mpr (hA.le.trans hx.1)
    _ = ENNReal.ofReal (Real.log (B / A)) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hAB,
          integral_inv_of_pos hA (hA.trans_le hAB)]

theorem ioiBound {p : ℕ} [Fact p.Prime] {f g : ℝ → ℝ≥0} {δ A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hδ : 0 ≤ δ)
    (hfg : ∀ μ, |(f μ : ℝ) - g μ| ≤ δ) (hsupp : ∀ μ, f μ ≠ g μ → μ ∈ Set.Icc A B) :
    ArithmeticProofFramework.PrimePowerModules.hasSumGtSum p (aevalEqRange p f) (aevalEqRange p g) ≤ δ ^ 2 * Real.log (B / A) := by
  unfold ArithmeticProofFramework.PrimePowerModules.hasSumGtSum
  have hB : 0 < B := hA.trans_le hAB
  have differentiableOnEqExp : 0 ≤ Real.log (B / A) := Real.log_nonneg ((one_le_div hA).mpr hAB)
  have hptImpl : ∀ μ, (((aevalEqRange p f μ : ℝ≥0) : ℝ) - (aevalEqRange p g μ : ℝ≥0)) ^ 2 ≤
      (Set.Icc A B).indicator (fun _ => δ ^ 2) μ := by
    intro μ
    unfold aevalEqRange
    by_cases hI : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p
    · rw [Set.indicator_of_mem hI, Set.indicator_of_mem hI]
      by_cases hfg' : f μ = g μ
      · rw [hfg', sub_self]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact Set.indicator_nonneg (fun _ _ => sq_nonneg δ) μ
      · rw [Set.indicator_of_mem (hsupp μ hfg')]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hfg μ) 2
    · rw [Set.indicator_of_notMem hI, Set.indicator_of_notMem hI]
      simp only [NNReal.coe_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact Set.indicator_nonneg (fun _ _ => sq_nonneg δ) μ
  have hfin : ArithmeticProofFramework.ResidueGeometry.logMeasure p (Set.Icc A B) < ⊤ :=
    (measureLeENNReal p hA hAB).trans_lt ENNReal.ofReal_lt_top
  have hint : Integrable ((Set.Icc A B).indicator (fun _ => δ ^ 2)) (ArithmeticProofFramework.ResidueGeometry.logMeasure p) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const hfin.ne
  calc ∫ μ, (((aevalEqRange p f μ : ℝ≥0) : ℝ) - (aevalEqRange p g μ : ℝ≥0)) ^ 2 ∂ArithmeticProofFramework.ResidueGeometry.logMeasure p
      ≤ ∫ μ, (Set.Icc A B).indicator (fun _ => δ ^ 2) μ ∂ArithmeticProofFramework.ResidueGeometry.logMeasure p :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hint
          (Filter.Eventually.of_forall hptImpl)
    _ = (ArithmeticProofFramework.ResidueGeometry.logMeasure p).real (Set.Icc A B) * δ ^ 2 := by
        rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
    _ ≤ Real.log (B / A) * δ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg δ)
        exact ENNReal.toReal_le_of_le_ofReal differentiableOnEqExp (measureLeENNReal p hA hAB)
    _ = δ ^ 2 * Real.log (B / A) := mul_comm _ _

end ZeroFreeHalfPlane.HcposHceilTheory
