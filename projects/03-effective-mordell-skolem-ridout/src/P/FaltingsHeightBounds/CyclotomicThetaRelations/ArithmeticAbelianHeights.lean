module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.RangeConditionCondition
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.LamBoundAlgebraMap

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

theorem arithmeticAbelianHeights_39 : MatrixSiegelCondition_37 :=
  fun g M τ _ hτ c => lamBoundAlgebraMap g M τ hτ c

end Arithmetic.AbelianHeights
