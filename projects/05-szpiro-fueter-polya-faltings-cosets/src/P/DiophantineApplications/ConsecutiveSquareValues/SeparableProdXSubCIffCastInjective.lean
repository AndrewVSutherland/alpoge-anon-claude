module

public import P.DiophantineApplications.ConsecutiveSquareValues.CorollariesCondition2

@[expose] public section

namespace Corollaries

open Polynomial

theorem separableProdXSubCIffCastInjective : RangeSeparableCondition := fun J =>
  ⟨separable_prod_X_sub_C_iff'.2 fun _ _ _ _ h => Nat.cast_injective h, by
    rw [rangeInProof_14, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]⟩

end Corollaries
