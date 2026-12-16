module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.ResidueConePoints.TransvectionCones.AppIncGt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.CoeUnionPrimesTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem matrixConditionCone (w : ZeroFreeHalfPlane.PairMemDomUpperData) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a)
    {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) : IsPolarToInvariants (w.coneImpl P n a E) := by
  unfold PairMemDomUpperData.coneImpl
  split_ifs with h
  · have hN : IsPolarToInvariants (spanRange (w.sys P h) n a E) := (ZeroFreeHalfPlane.Cone.spanRange_4 (w.sys P h) ha).isCentered E hE
    rw [matrixConditionIffPolynomialIff] at hN ⊢
    rw [← ZeroFreeHalfPlane.polynomialIffIdentity_5, hN, Core.valueEqZero_31]
  · intro q _
    simp

end ZeroFreeHalfPlane.Field.QuantitativeImpl.CoeUnionPrimesTheory
