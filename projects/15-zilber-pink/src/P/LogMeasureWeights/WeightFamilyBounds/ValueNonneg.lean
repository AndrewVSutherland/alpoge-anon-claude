module
public import P.LogMeasureWeights.ConePointAverages.ToNNReal
import P.PrimeDigitModels.WeightApproximation.HUIoo

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.MvPolynomialPolynomialConstBallData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem finrankZModLeMeasure {a a' : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (ha' : MeasurableCondition n a') {δ : ℝ}
    (h : ∀ m, ∀ μ ∈ windowRange p, |(a m μ : ℝ) - a' m μ| ≤ δ) :
    finrankZMod p n a a' ≤ n * (δ ^ 2 * (logMeasure p).real Set.univ) := by
  have hm : ∀ m ∈ Finset.range n, hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p (a m)) (ZeroFreeHalfPlane.aevalEqRange p (a' m)) ≤ δ ^ 2 * (logMeasure p).real Set.univ := by
    intro m _
    have hptImpl : ∀ μ, (((ZeroFreeHalfPlane.aevalEqRange p (a m) μ : ℝ≥0) : ℝ) - (ZeroFreeHalfPlane.aevalEqRange p (a' m) μ : ℝ≥0)) ^ 2 ≤ δ ^ 2 := by
      intro μ
      by_cases hμ : μ ∈ windowRange p
      · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h m μ hμ) 2
      · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, NNReal.coe_zero, sub_zero]
        nlinarith [sq_nonneg δ]
    calc hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p (a m)) (ZeroFreeHalfPlane.aevalEqRange p (a' m))
        ≤ ∫ _μ, δ ^ 2 ∂logMeasure p := by
          unfold hasSumGtSum
          exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall hptImpl)
      _ = δ ^ 2 * (logMeasure p).real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
  calc finrankZMod p n a a' ≤ ∑ _m ∈ Finset.range n, δ ^ 2 * (logMeasure p).real Set.univ := Finset.sum_le_sum hm
    _ = n * (δ ^ 2 * (logMeasure p).real Set.univ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem valueNonneg_77 (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) :
    0 ≤ rangeToNNReal p n N a c := by
  unfold rangeToNNReal
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ => ?_)
  refine setIntegral_nonneg (by unfold windowRange; exact measurableSet_Ioo) fun μ hμ => ?_
  have h := toNNRealBound_4 (N := N) (a - c) m hμ
  have h0 : (0 : ℝ) ≤ toNNRealMin N (a - c) m μ := NNReal.coe_nonneg _
  have h1 : (toNNRealMin N (a - c) m μ : ℝ) ≤ toNNRealInProof_5 N (a - c) m μ := by exact_mod_cast h
  nlinarith

end ZeroFreeHalfPlane.Cone.MvPolynomialPolynomialConstBallData
