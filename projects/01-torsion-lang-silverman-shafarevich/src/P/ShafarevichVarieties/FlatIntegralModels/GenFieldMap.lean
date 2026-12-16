import P.ShafarevichVarieties.FlatIntegralModels.CutOutInWeight
import P.ShafarevichVarieties.FlatIntegralModels.DetLog

set_option autoImplicit false

namespace ProjectiveVarieties.W
open SmoothHypersurfaces.EffectiveFormImpl

theorem genFieldMap : CramerGeneratesSolutionsGlobalData → PrimrecFactorialCondition → IsDomainIsDiscreteValuationRing_2 := fun o _ _ _ _ _ _ _ _ _ φ G _ _ h n =>
  have m := hMap_51.rangeEqIdeal o.gen o.field o.hMap_47 φ G h n
  ⟨_, m.1, m.2, fun _ => Iff.rfl⟩

end ProjectiveVarieties.W
