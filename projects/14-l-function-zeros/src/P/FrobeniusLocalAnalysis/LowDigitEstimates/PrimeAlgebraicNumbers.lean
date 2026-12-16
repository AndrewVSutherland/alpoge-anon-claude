module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_5
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def UltrafilterTendstoTendstoCharZero (E : LocalResolutionData L) (m r₁ r₂ : ℕ) (F F' : ℕ → MvPolynomialSubringCondition L) : Prop :=
  1 ≤ m ∧ (m : ℝ) ≤ E.Z ∧ m ≤ E.sc.n ∧ ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 ∧ E.SubmoduleLenCondition m r₁ F ∧ E.SubmoduleLenCondition m r₂ F' ∧
    E.LogCondition_4 (F r₁) (F' r₂)

def primeAlgebraicNumbers (E : LocalResolutionData L) (m r₁ r₂ : ℕ) {ι : Type} (t : ι → ℕ × ℕ) (q : ι → ℕ) : Prop :=
  (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) ∧ (∀ z, E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) (q z)) ∧ ∀ z, IntegralIdentityLogCondition E.w E.sc m (q z)

end ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_5

end
