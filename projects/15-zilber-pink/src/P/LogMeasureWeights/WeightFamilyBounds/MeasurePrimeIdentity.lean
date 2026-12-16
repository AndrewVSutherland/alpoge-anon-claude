module
public import P.ResidueConePoints.ProfileSpans.LabSpanRange
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.MeasureEqLog
public import P.LogMeasureWeights.WeightFamilyBounds.GamLeCard
public import P.LogMeasureWeights.InterlacedWeightRecursion.MvPolynomial

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.CoeNnrealRealOfBoundTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules

variable {p : ℕ} [Fact p.Prime]

private theorem measurableSetInProof_4 : MeasurableSet (windowRange p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (filterIndicatorPrime (p := p)).1.1

theorem measurePrimeBound {f g : ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ μ ∈ windowRange p, (f μ : ℝ) ≤ B)
    (hg : ∀ μ ∈ windowRange p, (g μ : ℝ) ≤ 1) : weightInner p (ZeroFreeHalfPlane.aevalEqRange p f) (ZeroFreeHalfPlane.aevalEqRange p g) ≤ B * Real.log p := by
  have := ZeroFreeHalfPlane.ComplexCarrier.isFiniteMeasureMeasure (p := p)
  have hc : ∫ _μ, B ∂logMeasure p = B * Real.log p := by
    simp only [integral_const, smul_eq_mul, ZeroFreeHalfPlane.ComplexCarrier.measureEqLog]
    ring
  unfold weightInner
  rw [← hc]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
    (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ windowRange p
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
    have h1 := hf μ hμ
    have h2 := hg μ hμ
    have h3 := NNReal.coe_nonneg (f μ)
    have h4 := NNReal.coe_nonneg (g μ)
    nlinarith
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, hB]

theorem measurePrimeIdentity_7 {f g f' g' : ℝ → ℝ≥0} (h : ∀ μ ∈ windowRange p, (f μ : ℝ) * g μ = f' μ * g' μ) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p f) (ZeroFreeHalfPlane.aevalEqRange p g) = weightInner p (ZeroFreeHalfPlane.aevalEqRange p f') (ZeroFreeHalfPlane.aevalEqRange p g') := by
  unfold weightInner
  congr 1
  funext μ
  by_cases hμ : μ ∈ windowRange p
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
    exact h μ hμ
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]

private theorem integrableGtProd {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) :
    Integrable (fun μ => ((ZeroFreeHalfPlane.aevalEqRange p f μ : ℝ) * ZeroFreeHalfPlane.aevalEqRange p g μ)) (logMeasure p) := by
  have := ZeroFreeHalfPlane.ComplexCarrier.isFiniteMeasureMeasure (p := p)
  obtain ⟨FInProof, hBf⟩ := hfb
  obtain ⟨KerIsOfFinAddOrderRangeKerData, hBg⟩ := hgb
  have hm : Measurable fun μ => ((ZeroFreeHalfPlane.aevalEqRange p f μ : ℝ) * ZeroFreeHalfPlane.aevalEqRange p g μ) :=
    ((hf.indicator measurableSetInProof_4).coe_nnreal_real).mul
      ((hg.indicator measurableSetInProof_4).coe_nnreal_real)
  refine Integrable.of_bound hm.aestronglyMeasurable ((FInProof : ℝ) * KerIsOfFinAddOrderRangeKerData) (Filter.Eventually.of_forall fun μ => ?_)
  have h1 : (ZeroFreeHalfPlane.aevalEqRange p f μ : ℝ) ≤ FInProof := by
    by_cases hμ : μ ∈ windowRange p
    · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]; exact_mod_cast hBf μ
    · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]
  have h2 : (ZeroFreeHalfPlane.aevalEqRange p g μ : ℝ) ≤ KerIsOfFinAddOrderRangeKerData := by
    by_cases hμ : μ ∈ windowRange p
    · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]; exact_mod_cast hBg μ
    · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul h1 h2 (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)

private theorem measurePrimeIdentity_5 {f f' g : ℝ → ℝ≥0} (hf : Measurable f) (hf' : Measurable f') (hg : Measurable g)
    (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (hBBound_15 : ∃ B : ℝ≥0, ∀ μ, f' μ ≤ B) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p (f + f')) (ZeroFreeHalfPlane.aevalEqRange p g) =
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p f) (ZeroFreeHalfPlane.aevalEqRange p g) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p f') (ZeroFreeHalfPlane.aevalEqRange p g) := by
  unfold weightInner
  rw [← integral_add (integrableGtProd hf hg hfb hgb) (integrableGtProd hf' hg hBBound_15 hgb)]
  congr 1
  funext μ
  by_cases hμ : μ ∈ windowRange p
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, Pi.add_apply, NNReal.coe_add]
    ring
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]

private theorem measurePrimeIdentity_8 (c : ℝ≥0) (f g : ℝ → ℝ≥0) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c • f)) (ZeroFreeHalfPlane.aevalEqRange p g) = c * weightInner p (ZeroFreeHalfPlane.aevalEqRange p f) (ZeroFreeHalfPlane.aevalEqRange p g) := by
  unfold weightInner
  rw [← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ windowRange p
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]

end ZeroFreeHalfPlane.CoeNnrealRealOfBoundTheory
