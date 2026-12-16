import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.AlternantForms.RangeEqIdeal2

namespace ProjectiveVarieties
theorem satProjectiveVarietiesMap : SmoothHypersurfacesSatGenFlowData → IsDomainIsLocalRingCondition := fun k => LieCastCondition.rangeEqIdeal k.sat
end ProjectiveVarieties
