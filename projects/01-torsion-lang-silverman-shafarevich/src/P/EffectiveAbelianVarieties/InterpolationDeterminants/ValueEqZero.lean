import P.EffectiveAbelianVarieties.InterpolationDeterminants.AckAddSubgroup
import P.EffectiveAbelianVarieties.InterpolationDeterminants.RangeEqIdeal
set_option autoImplicit false

open CanonicalHeights.P.PlaceWithZeroCondition in
theorem CanonicalHeights.P.valueEqZero_11 : CanonicalHeights.FinrankSubmoduleCondition := by
  unfold CanonicalHeights.FinrankSubmoduleCondition
  intro Z J _ f A B h
  exact rangeEqIdeal f A B h
