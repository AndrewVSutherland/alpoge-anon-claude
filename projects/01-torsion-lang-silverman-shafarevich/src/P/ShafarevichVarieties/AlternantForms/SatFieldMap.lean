import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.DerivationsAtValuations.RangeEqIdeal2

namespace ProjectiveVarieties
theorem satFieldMap : SmoothHypersurfacesSatGenFlowData → IdealIsHomogeneousCondition := fun k => PrimesIntegralIdentityCondition.rangeEqIdeal k.sat k.field
end ProjectiveVarieties
