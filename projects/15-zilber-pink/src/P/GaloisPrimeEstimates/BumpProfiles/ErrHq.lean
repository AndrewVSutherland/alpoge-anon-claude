module
public import P.GaloisPrimeEstimates.BumpProfiles.NonemptyOfIsPushforward
public import P.GaloisPrimeEstimates.ProfileRealization.Restrict
public import P.GaloisPrimeEstimates.BumpProfiles.ErrHq2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
namespace MvPolynomialReflMoveIntegerCases
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem errHq {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G l : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G)
    (hLogLeS : ∀ P ∈ ω.S, Real.log P ≤ S) : NeZeroErrCondition w ω S G l := by
  intro β e q q' _ _ B err he hq hq' hqqImpl hB hErrBound h
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have h' := PairMemDomUpperData.SrcCompatAevalIffTgtData.restrictImpl_2 hreg (ZeroFreeHalfPlane.MvPolynomialReflMoveIntegerCases.primesGt_4 hS1 hLogLeS he) (by simp; linarith [hreg.1.1]) hq hq'
    (fun _ => hqqImpl) hB hErrBound h
  refine monoInProof w h' ?_ le_rfl
  have : S ^ 30 ≤ S ^ 45 := pow_le_pow_right₀ hS1 (by norm_num)
  linarith

end MvPolynomialReflMoveIntegerCases
end ZeroFreeHalfPlane.Field.QuantitativeImpl
