module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.MeasurableConditionAlgebraic
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.LogIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open scoped NNReal NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.NeZeroAlgebraicNumbersResData.XEqTsubPosOfLtTheory

open ArithmeticProofFramework RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def quantitativeInProof_4 (p : valuationSubringInProof L) : ℝ≥0 := (((p.1.P : ℕ) ^ (logIdealRingHom p - 1) : ℕ) : ℝ≥0)

theorem quantitativeIdentity (p : valuationSubringInProof L) : (quantitativeInProof_4 p : ℝ) = quantitativeInProof_2 p := by
  simp [quantitativeInProof_4, quantitativeInProof_2, quantitativeInProof]

theorem oneBound_36 (p : valuationSubringInProof L) : 1 ≤ quantitativeInProof_2 p := (KerNeTopDvdPrimePowTheory.logIdentity_12 p).1

theorem valueEqZero_12 {L' : Type} [CompleteRankLattice L'] {x x' : L2Filtration L'} (h : L2Filtration.IsOpposite x x') (t : ℝ≥0) :
    L2Filtration.IsOpposite (t • x) (t • x') := by
  unfold L2Filtration.IsOpposite at *
  rw [← boxIdentity, h, RadialMetricAction.valueEqZero_10]

theorem smulStep {L' : Type} [CompleteRankLattice L'] {x x' z : L2Filtration L'} (h : L2Filtration.PairingsCancelOnSteps x x' z) (t : ℝ≥0) :
    L2Filtration.PairingsCancelOnSteps (t • x) (t • x') z := by
  intro a
  have h' := h a
  unfold L2Filtration.PairingsCancelAt at *
  rw [matrixIdentity_2, matrixIdentity_2, ← mul_add, h', mul_zero]

theorem xLeSqrt {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (h : a ^ 2 ≤ B ^ 2) : a ≤ B := by
  nlinarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.NeZeroAlgebraicNumbersResData.XEqTsubPosOfLtTheory
