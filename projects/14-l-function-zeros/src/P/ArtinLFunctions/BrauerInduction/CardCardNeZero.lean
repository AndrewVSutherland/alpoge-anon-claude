module

public import P.ArtinLFunctions.BrauerInduction.ArtinLSeriesCondition

@[expose] public section

namespace ArtinLSeries

open scoped Classical

open Module


theorem cardCardNeZero_2 : FiniteDimensionalRepresentation_3 := by
  intro G _ _ V _ _ _ ρ
  have hNeInProof : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  letI : Invertible (Fintype.card G : ℂ) := invertibleOfNonzero hNeInProof
  rw [← (Representation.isProj_averageMap ρ).trace, Nat.card_eq_fintype_card]
  simp [Representation.character, Representation.averageMap, GroupAlgebra.average,
    _root_.map_sum]

end ArtinLSeries
