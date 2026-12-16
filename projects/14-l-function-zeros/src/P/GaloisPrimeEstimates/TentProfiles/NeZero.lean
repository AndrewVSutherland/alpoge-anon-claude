module
public import P.LogMeasureWeights.InterlacedWeightRecursion.SubmoduleZModCondition
import P.GaloisPrimeEstimates.PiecewiseProfileBounds.ToFunInl

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem neZeroInProof_5 (w : PairMemDomUpperData) {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ} {V : Fin 2 → MixedSampleSpace → ℤ}
    {q HsImpl : ℕ} [NeZero q] (hR : SubmoduleZModCondition_3 ω S n V q HsImpl) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    MeasurableConditionCondition_2 w ω S G n V := by
  exact LocHeadConsTheory.leSelfPow w hreg hR hn

theorem neZeroInProof_6 (w : PairMemDomUpperData) {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ} {V : Fin 2 → MixedSampleSpace → ℤ}
    {q HsImpl : ℕ} [NeZero q] (hR : SubmoduleZModCondition_3 ω S n V q HsImpl) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    MeasurableConditionCondition_3 w ω S G n V q := by
  exact LocHeadConsTheory.notNonemptyIffEqEmptySumEmpty_2 w hreg hR hn

end ZeroFreeHalfPlane
