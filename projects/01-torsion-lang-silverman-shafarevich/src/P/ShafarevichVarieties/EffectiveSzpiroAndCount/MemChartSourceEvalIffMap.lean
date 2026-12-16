import P.ShafarevichVarieties.EffectiveSzpiroAndCount.HeightTransfer
import P.ShafarevichVarieties.EffectiveSzpiroAndCount.AevalEquivMinpoly

set_option autoImplicit false
namespace SmoothHypersurfaces.EffectiveFormImpl

theorem memChartSourceEvalIffMap : MvPolynomialIsHomogeneousCondition_41 := fun n e L _ P he hP h i => by
  simpa only [Fintype.card_fin] using oneBound_21.cardMemIdeal he P hP h i

end SmoothHypersurfaces.EffectiveFormImpl
