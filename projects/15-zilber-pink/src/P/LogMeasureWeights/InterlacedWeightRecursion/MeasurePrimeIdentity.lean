module
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.MeasureEqLog
public import P.LogMeasureWeights.InterlacedWeightRecursion.ToNNRealEqLam
public import P.LogMeasureWeights.ConePointAverages.ValuationIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.IntegralConstIntegralMonoOfNonnegTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules

variable {p : ℕ} [Fact p.Prime]

theorem measurePrimeBound {f g : ℝ → ℝ≥0} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ μ ∈ windowRange p, (f μ : ℝ) * g μ ≤ B) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p f) (ZeroFreeHalfPlane.aevalEqRange p g) ≤ B * Real.log p := by
  haveI := ZeroFreeHalfPlane.ComplexCarrier.isFiniteMeasureMeasure (p := p)
  unfold weightInner
  calc ∫ μ, ((ZeroFreeHalfPlane.aevalEqRange p f μ : ℝ) * ZeroFreeHalfPlane.aevalEqRange p g μ) ∂logMeasure p ≤ ∫ _μ, B ∂logMeasure p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity) (integrable_const B)
          (Filter.Eventually.of_forall fun μ => ?_)
        simp only [ZeroFreeHalfPlane.aevalEqRange]
        by_cases h : μ ∈ windowRange p
        · simpa [Set.indicator_of_mem h] using hB μ h
        · simp [Set.indicator_of_notMem h, hB0]
    _ = B * Real.log p := by rw [integral_const, smul_eq_mul, ZeroFreeHalfPlane.ComplexCarrier.measureEqLog, mul_comm]

theorem measurePrimeIdentity_6 {f g f' g' : ℝ → ℝ≥0} (h : ∀ μ ∈ windowRange p, f μ * g μ = f' μ * g' μ) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p f) (ZeroFreeHalfPlane.aevalEqRange p g) = weightInner p (ZeroFreeHalfPlane.aevalEqRange p f') (ZeroFreeHalfPlane.aevalEqRange p g') := by
  unfold weightInner
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [ZeroFreeHalfPlane.aevalEqRange]
  by_cases hμ : μ ∈ windowRange p
  · simp only [Set.indicator_of_mem hμ]; exact_mod_cast h μ hμ
  · simp [Set.indicator_of_notMem hμ]

theorem measurePrimeIdentity_14 {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : Measurable g) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (hh : Measurable h) (coneInProof_47 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p (f + g)) (ZeroFreeHalfPlane.aevalEqRange p h) = weightInner p (ZeroFreeHalfPlane.aevalEqRange p f) (ZeroFreeHalfPlane.aevalEqRange p h) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p g) (ZeroFreeHalfPlane.aevalEqRange p h) := by
  unfold weightInner
  rw [← integral_add (ZeroFreeHalfPlane.Cone.integrableGtMeasure (Cone.filterInProof_7 hf hfb).1 (Cone.filterInProof_7 hh coneInProof_47).1)
    (ZeroFreeHalfPlane.Cone.integrableGtMeasure (Cone.filterInProof_7 hg hgb).1 (Cone.filterInProof_7 hh coneInProof_47).1)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [ZeroFreeHalfPlane.aevalEqRange]
  by_cases hμ : μ ∈ windowRange p
  · simp [Set.indicator_of_mem hμ]; ring
  · simp [Set.indicator_of_notMem hμ]

end ZeroFreeHalfPlane.IntegralConstIntegralMonoOfNonnegTheory
