import P.ShafarevichVarieties.ComputableHeightBounds.IdealLeOne
import P.ShafarevichVarieties.ComputableHeightBounds.CoeffMapEvalIffMap

namespace ProjectiveVarieties.E

theorem finrankConditionComputable : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → ComputableMonotoneCondition_2 → IsHomogeneousCondition_2 → CoeffFinrankCondition → FinrankCondition_2 → ProjectiveVarietiesCondition_15 → ComputableNumberFieldCondition_10 → ComputableCondition_4 InrGtCondition_3 → ComputableFinrankCondition :=
  fun o e => CharZeroIsAlgClosedCondition_6.idealLeOne o e (coeffMapEvalIffMap o e)

end ProjectiveVarieties.E
