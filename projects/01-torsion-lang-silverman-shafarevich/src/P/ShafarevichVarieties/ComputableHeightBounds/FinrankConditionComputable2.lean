import P.ShafarevichVarieties.ComputableHeightBounds.IdealLeOne
import P.ShafarevichVarieties.ComputableHeightBounds.CoeffMapEvalIffMap

namespace ProjectiveVarieties.E
open SmoothHypersurfaces.EffectiveFormImpl

theorem finrankConditionComputable_4 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → IsHomogeneousCondition_2 → CoeffFinrankCondition → FinrankCondition_2 → PrimrecNumberFieldCondition → ComputableCondition_4 InrGtCondition_2 → FinrankDiscrCondition_2 :=
  fun o e => CharZeroIsAlgClosedCondition_6.powEqDet o e (coeffMapEvalIffMap o e)

end ProjectiveVarieties.E
