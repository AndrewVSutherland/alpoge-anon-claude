import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData
import P.ShafarevichVarieties.FlatIntegralModels.TransitionMap

namespace ProjectiveVarieties.D

theorem satGenMap : SmoothHypersurfacesBGtSummandData → IdealIsSmoothCondition := fun o _ _ _ _ _ _ => BallDifferentiableOnCondition.aevalEqRange o.sat o.gen o.field o.hMap_47 o.derive o.bGt

end ProjectiveVarieties.D
