import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.IdealLSeries.ExistsNumberField
import P.ClassFieldTheory.IdealLSeries.DifferentiableAnalyticOnNhd

namespace DeductionImpl

theorem deductionMap : NumberFieldDifferentiableCondition_3 → NumberFieldCondition_25 := by
  intro hopenInProof K _ _ c
  obtain ⟨M, _, _, h⟩ := DeductionImpl.InfinitePlaceIsMaximalTheory.existsNumberField_10 c
  exact DeductionImpl.InfinitePlaceIsMaximalTheory.differentiableAnalyticOnNhd hopenInProof h

end DeductionImpl
