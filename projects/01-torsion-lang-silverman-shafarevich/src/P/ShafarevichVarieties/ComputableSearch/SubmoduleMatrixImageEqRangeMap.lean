import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.ComputableSearch.Delta

set_option autoImplicit false
noncomputable section

namespace ProjectiveVarieties.E

theorem submoduleMatrixImageEqRangeMap : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → CharZeroIntermediateFieldCondition_31 := by
  intro _ _ N c k L _ _ _ _ ξ κ G σ ht hG hi h2 hw
  exact submoduleMatrix_16.rangeEqIdeal ξ κ G σ _ ht hG hi (Set.image_eq_range ξ _) h2 hw

end ProjectiveVarieties.E
