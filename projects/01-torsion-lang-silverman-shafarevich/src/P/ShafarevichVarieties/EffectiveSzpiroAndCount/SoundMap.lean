import P.ShafarevichVarieties.EffectiveSzpiroAndCount.Sound

set_option autoImplicit false

namespace SmoothHypersurfaces.EffectiveFormImpl

theorem soundMap : MvPolynomialTotalDegreeCondition_9 → CharZeroAbsoluteValueCondition_3 := fun _ ι κ L _ _ _ b c y h h' w hc hy => logHeightDistinct.sound ι κ L b c y h h' w hc hy

end SmoothHypersurfaces.EffectiveFormImpl
