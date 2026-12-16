module
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.SubmoduleZModCondition
import P.GaloisPrimeEstimates.PiecewiseProfileBounds.LeSelfPow
import P.GaloisPrimeEstimates.PiecewiseProfileBounds.NotNonemptyIffEqEmptySumEmpty

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem neZeroInProof_5 (w : PairMemDomUpperData L) {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ}
    {V : Fin 2 → MixedSampleSpace → 𝓞 L} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.SubmoduleZModCondition_3 ω S n V β q)
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.MeasurableConditionCondition_2 ω S G n V := by
  exact LocHeadConsTheory.leSelfPow w hreg hR hn

theorem neZeroInProof_6 (w : PairMemDomUpperData L) {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ}
    {V : Fin 2 → MixedSampleSpace → 𝓞 L} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.SubmoduleZModCondition_3 ω S n V β q)
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.MeasurableConditionCondition_3 ω S G n V β q := by
  exact LocHeadConsTheory.notNonemptyIffEqEmptySumEmpty_2 w hreg hR hn

end ZeroFreeHalfPlane.Field.QuantitativeImpl
