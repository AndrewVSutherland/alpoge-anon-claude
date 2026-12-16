import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.ShafarevichVarieties.RegularPluriforms.GtFx
set_option autoImplicit false

namespace ProjectiveVarieties.B
theorem genHaveIMap : RingsProductRootAdaptData → CharZeroIsHomogeneousCondition_2 → CharZeroInrBoundCondition → BirationalCase.SzpiroImpl → BirationalCase.NumberFieldHeightOneSpectrum := fun o => hDataConditionGt.rangeEqIdeal o.sat o.gen o.field o.adjoinEqTop_2 o.smoothHypersurfaces_3
end ProjectiveVarieties.B
