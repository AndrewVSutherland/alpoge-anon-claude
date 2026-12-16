import P.ShafarevichVarieties.HolomorphicMaps.ValuationSubringMatrixConditionData
import P.ShafarevichVarieties.HolomorphicMaps.OfRealNormEqEnormSource
set_option autoImplicit false

namespace ProjectiveVarieties.Hodge

theorem allMap : MvPolynomialEvalCondition_2 → ContinuousDetCondition := fun C _ _ _ _ _ _ _ K _ h => ⟨hMap_57.mvPolynomialEqSubtype C h, hMap_57.all C K.integralIdentity h⟩

end ProjectiveVarieties.Hodge
