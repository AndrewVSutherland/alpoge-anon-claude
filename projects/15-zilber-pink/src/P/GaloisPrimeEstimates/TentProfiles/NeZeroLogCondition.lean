module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.RpowNonnegHouse
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.DigitExpansions.Submodule

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

def NeZeroLogCondition_2 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (β : L ≃ₐ[ℚ] L) (ω : TotalDegreeRegularCondition) (S G : ℝ), w.UltrafilterFilterAtTopUniformOnData ω S G →
    ∀ (Y n N' : ℕ) [NeZero (Y * N')], w.SubalgebraIdealCondition ω Y (S ^ c)⁻¹ →
      (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) ≤ S / 2 → S ^ c ≤ (Y : ℝ) →
      ∃ V : Fin 2 → MixedSampleSpace → 𝓞 L, w.SubmoduleZModCondition_3 ω S n V β (Y * N') ∧
        ∀ (t : ℝ) (k B i₀ : ℕ), S ^ c ≤ t → S ^ c ≤ (k : ℝ) → ((k : ℝ) * t) ^ c ≤ (Y : ℝ) → 2 ≤ B →
          (B : ℝ) ≤ S → i₀ + B + 3 ≤ n →
          w.MatrixMatrixCarrierCarrier ω S n V (minMaxMaxLam t ((k : ℝ) * t)) (1 / (2 * (B : ℝ))) i₀ (S⁻¹ ^ 8) (Y ^ 2) t
            ((k : ℝ) * t)
            (Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2))

end ZeroFreeHalfPlane.Field.QuantitativeImpl
