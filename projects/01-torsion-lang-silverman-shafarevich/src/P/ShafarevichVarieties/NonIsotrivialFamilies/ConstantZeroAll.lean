import P.ShafarevichVarieties.NonIsotrivialFamilies.EuclideanSpaceDerivation
import P.ShafarevichVarieties.NonIsotrivialFamilies.Nonnegative

namespace SmoothHypersurfaces

theorem constantZeroAll : PairSpaceCondition := by
  intro k A ι _ _ _ _ _ y D t
  obtain ⟨c, B, constantZeroImpl, d⟩ := SummableOfRatioNormEventuallyLeHasTheory.all D t
  refine ⟨c, 2 * B * (c + 1), by positivity, fun φ R r l => SummableOfRatioNormEventuallyLeHasTheory.aevalIff_8 (by positivity) φ fun a => ?_⟩
  obtain ⟨e, b, h⟩ := SummableOfRatioNormEventuallyLeHasTheory.ex t a
  exact h.mprInProof constantZeroImpl d φ r l

end SmoothHypersurfaces
