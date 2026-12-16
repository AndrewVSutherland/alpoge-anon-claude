module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.EvalIffLogCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairLatticeTheory

theorem divNonnegHeight_2 : NumberFieldCondition_20 := fun _ _ _ =>
  div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)

end Corollaries.EllipticTranscendence.PeriodPairLatticeTheory
