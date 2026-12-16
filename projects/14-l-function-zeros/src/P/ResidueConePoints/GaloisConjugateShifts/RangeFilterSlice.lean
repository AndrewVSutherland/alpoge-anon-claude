module

public import P.ResidueConePoints.GaloisConjugateShifts.Slice
public import P.ResidueConePoints.GaloisConjugateShifts.RangeFilterIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem rangeFilterSlice {N k M : ℕ} (f : Fin N → ℤ → ℕ) {h η : ℝ} (hh : 0 < h) (r : ℕ)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (D : ℕ) (Θ : ℝ) (α m : ℕ) :
    rangeFilter_8 (slice D Θ (artinLSeries_7 (n := k) f h η r h β i) α) h η m =
      rangeFilter_8 (slice D Θ (artinLSeries_7 (n := k) f 1 η r 1 β i) α) 1 η m := by
  have e : slice D Θ (artinLSeries_7 (n := k) f h η r h β i) α =
      fun j μ => slice D Θ (artinLSeries_7 (n := k) f 1 η r 1 β i) α j (μ / h) := by
    funext j μ
    simp only [slice, fieldSimpSumApply f hh η r β i j μ]
  rw [e, rangeFilterIdentity_4 _ hh]

end ArtinLSeries.GaloisConjugateShifts
