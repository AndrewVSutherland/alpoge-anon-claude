module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CorollariesCondition
public import Mathlib.FieldTheory.Galois.Infinite

public section

namespace Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory

private theorem isGaloisAlgebraic : IsGalois ℚ AlgebraicImpl :=
  isGalois_iff.mpr ⟨IsAlgClosure.separable ℚ AlgebraicImpl, IsAlgClosure.normal ℚ AlgebraicImpl⟩

theorem infiniteGaloisFixedFieldFixing : IntermediateFieldAlgebraicCondition_6 := by
  intro L x hx
  have := isGaloisAlgebraic
  rw [← InfiniteGalois.fixedField_fixingSubgroup L]
  exact (IntermediateField.mem_fixedField_iff _ _).mpr hx

end Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory
