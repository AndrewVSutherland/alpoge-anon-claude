import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.AlternantForms.LinearIndependentGtSubmodule

set_option autoImplicit false
namespace ProjectiveVarieties

theorem satMoveMap : SmoothHypersurfacesSatGenFlowData → MatrixValCondition_2 → IsDomainIsLocalRingCondition → IdealInrBoundCondition_2 → ValuationSubringPerfectField_2 → SubmoduleLiftCondition := fun k => ValInvImpTheory.rangeEqIdeal k.subst k.sat k.move k.smoothHypersurfaces_4

end ProjectiveVarieties
