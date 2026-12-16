module

public import P.ResidueConePoints.GaloisConjugateShifts.ContainsSpecialLinear
public import P.ResidueConePoints.ProfileSpans.LabSpanRange

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def slice (D : ℕ) (Θ : ℝ) (a : ℕ → ℝ → ℝ≥0) (α : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  min 1 (Real.toNNReal ((D : ℝ) * a j μ / Θ - α))

open Classical in
def rangeFilter_8 (s : ℕ → ℝ → ℝ≥0) (h η : ℝ) (m : ℕ) : ℤ → ℕ := fun k' =>
  ((Finset.range m).filter fun j =>
    ∀ μ : ℝ, h * Real.exp (k' * η) < μ → μ ≤ h * Real.exp ((k' + 1) * η) → s j μ = 1).card

def rangeIoc (s : ℕ → ℝ → ℝ≥0) (h β₀ : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, ∫ μ in Set.Ioc h (h * Real.exp β₀), (s j μ : ℝ) / h

end ArtinLSeries.GaloisConjugateShifts
