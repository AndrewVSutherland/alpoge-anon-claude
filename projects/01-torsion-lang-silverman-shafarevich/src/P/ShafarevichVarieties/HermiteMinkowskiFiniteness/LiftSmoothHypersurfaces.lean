import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.MonodromyEvalConditionGenerationData
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.ProveClosedDistanceConstraints
set_option autoImplicit false

namespace SmoothHypersurfaces
theorem liftSmoothHypersurfaces : CharZeroIsAlgClosureCondition_4 := fun K _ _ _ _ _ _ _ _ _ _ _ valuationSubringRatFunc_4 σ₀ h => R1Impl.lift K valuationSubringRatFunc_4 σ₀ h
end SmoothHypersurfaces
