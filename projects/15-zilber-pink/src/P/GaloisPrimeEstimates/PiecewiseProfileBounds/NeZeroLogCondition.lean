module
public import P.GaloisPrimeEstimates.DigitExpansions.Submodule
public import P.LogMeasureWeights.InterlacedWeightRecursion.SubmoduleZModCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

def NeZeroLogCondition_2 : Prop :=
  ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (ω : TotalDegreeRegularCondition) (S G : ℝ), UltrafilterFilterAtTopUniformOnData ω S G →
    ∀ (t : ℝ) (k Y B i₀ n N' : ℕ) [NeZero (Y * N')],
      S ^ c ≤ t → S ^ c ≤ (k : ℝ) → ((k : ℝ) * t) ^ c ≤ (Y : ℝ) → ω.ValFrameCondition Y (S ^ c)⁻¹ →
      2 ≤ B → (B : ℝ) ≤ S → i₀ + B + 3 ≤ n →
      (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ) → Real.log ((Y * N' : ℕ) : ℝ) ≤ S / 2 →
      MatrixMatrixCarrierCarrier w ω S n (submoduleInProof_156 Y N') (minMaxMaxLam t ((k : ℝ) * t)) (1 / (2 * (B : ℝ))) i₀ (S⁻¹ ^ 8)
          (2 * Y) t ((k : ℝ) * t) (Real.sqrt (2 * Real.log ((Y * N' : ℕ) : ℝ) + 2)) ∧
        SubmoduleZModCondition_3 ω S n (submoduleInProof_156 Y N') (Y * N') Y

end ZeroFreeHalfPlane
