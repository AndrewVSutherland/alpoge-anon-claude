module
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.MeasureEqLog

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane.Cone

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (IsSymmSubCondition : PrimePowerFiltrationSystem D)

theorem measurePrimeLeLog_2 {B : ℝ} (hB : 0 ≤ B) {f : ℝ → ℝ≥0} (hf : ∀ μ, (f μ : ℝ) ≤ B) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p f) (ZeroFreeHalfPlane.aevalEqRange p f) ≤ B ^ 2 * Real.log p := by
  haveI := ZeroFreeHalfPlane.ComplexCarrier.isFiniteMeasureMeasure (p := p)
  have hle : ∀ μ, ((ZeroFreeHalfPlane.aevalEqRange p f μ : ℝ≥0) : ℝ) ≤ B := fun μ =>
    (NNReal.coe_le_coe.2 (Set.indicator_le_self _ f μ)).trans (hf μ)
  unfold weightInner
  calc ∫ μ, ((ZeroFreeHalfPlane.aevalEqRange p f μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p f μ : ℝ)) ∂logMeasure p ≤ ∫ _μ, B ^ 2 ∂logMeasure p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
          (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
        rw [sq]
        exact mul_le_mul (hle μ) (hle μ) (NNReal.coe_nonneg _) hB
    _ = B ^ 2 * Real.log p := by
        rw [integral_const, smul_eq_mul, ZeroFreeHalfPlane.ComplexCarrier.measureEqLog, mul_comm]

theorem logBound_237 {n : ℕ} {B : ℝ} (hB : 0 ≤ B) {a : ℕ → ℝ → ℝ≥0} (ha : ∀ i μ, (a i μ : ℝ) ≤ B) :
    cardEqT p n a a ≤ n * (B ^ 2 * Real.log p) := by
  unfold cardEqT
  calc ∑ i ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a i)) (ZeroFreeHalfPlane.aevalEqRange p (a i))
      ≤ ∑ _i ∈ Finset.range n, B ^ 2 * Real.log p :=
        Finset.sum_le_sum fun i _ => measurePrimeLeLog_2 hB (ha i)
    _ = n * (B ^ 2 * Real.log p) := by simp

theorem spanRangeLeLog {n : ℕ} {M : ℝ} (hM : 0 ≤ M) {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a)
    (ha4 : ∀ i μ, (a i μ : ℝ) ≤ 4 * M) {L : MixedSampleSpace → ZMod (p ^ n)} (hL : IsUniformLocal L) :
    radius (spanRange IsSymmSubCondition n a L) ^ 2 ≤ 16 * M ^ 2 * (n * Real.log p) := by
  rw [← matrixEqPow, matrixIdentity_47 IsSymmSubCondition ha ha hL]
  calc cardEqT p n a a ≤ n * ((4 * M) ^ 2 * Real.log p) := logBound_237 (by linarith) ha4
    _ = 16 * M ^ 2 * (n * Real.log p) := by ring

theorem submoduleMatrixSpanRange_6 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) {L : MixedSampleSpace → ZMod (p ^ n)} (hL : IsUniformLocal L) :
    IsFixedByStabilizer L (spanRange IsSymmSubCondition n a L) := by
  refine IsFixedByStabilizer.mono (submoduleMatrixEqSpanRange IsSymmSubCondition ha le_rfl hL).1 ?_
  intro ω ω' hω
  simp only [Function.comp_apply, hω]

theorem spanRangeLePow (hw : IooCondition) {n : ℕ} {M : ℝ} (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M)
    {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (ha4 : ∀ i μ, (a i μ : ℝ) ≤ 4 * M)
    (hc4Impl : ∀ i μ, (c i μ : ℝ) ≤ 4 * M) {L L' : MixedSampleSpace → ZMod (p ^ n)} (hL : IsUniformLocal (pairVariables L L')) :
    radius (spanRange IsSymmSubCondition n a L ⊞₂ spanRange IsSymmSubCondition n c L') ≤ 6 * M ^ 2 := by
  obtain ⟨hL₁, hL₂, hI⟩ := indepIff.1 hL
  have hM0Impl : 0 ≤ M := by linarith
  have h0 : conePairing (spanRange IsSymmSubCondition n a L) (spanRange IsSymmSubCondition n c L') = 0 :=
    matrixEqZero_3 hI ((spanRange_4 IsSymmSubCondition ha).isCentered L hL₁) (submoduleMatrixSpanRange_6 IsSymmSubCondition ha hL₁) (submoduleMatrixSpanRange_6 IsSymmSubCondition hc hL₂)
  have hx := spanRangeLeLog IsSymmSubCondition hM0Impl ha ha4 hL₁
  have hy := spanRangeLeLog IsSymmSubCondition hM0Impl hc hc4Impl hL₂
  have hb : 16 * M ^ 2 * (n * Real.log p) ≤ 16 * M ^ 2 * M := by gcongr
  have h3 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have h2 : radius (spanRange IsSymmSubCondition n a L ⊞₂ spanRange IsSymmSubCondition n c L') ^ 2 ≤ (6 * M ^ 2) ^ 2 := by
    rw [powEqMatrix, h0]
    nlinarith
  exact (pow_le_pow_iff_left₀ (valueNonneg _) (by positivity) two_ne_zero).1 h2

end ZeroFreeHalfPlane
