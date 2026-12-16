import P.ShafarevichVarieties.EffectiveVarietyCounts.ComputableConditionCountPData
import P.ShafarevichVarieties.EffectiveVarietyCounts.MapsComputableMap2
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl ProjectiveVarieties.E ProjectiveVarieties.B ProjectiveVarieties.C ProjectiveVarieties.K.GeneralPositionImpl

namespace ProjectiveVarieties.L

theorem mapsComputableMap_2 : ConductorGenConditionEffectiveData → IdealAlgebraicClosureCondition_2 := by
  intro o
  obtain ⟨G, morMvPolynomialGt, h⟩ := o.maps
  refine ⟨fun σ => G (σ + 1), morMvPolynomialGt.comp Computable.succ, ?_⟩
  intro σ N n d K _ _ S hσ I R _ _ x g f
  obtain ⟨gt, T, ξ, a, b, c⟩ := C.CharZeroIsAlgClosedCondition_6.rangeEqIdeal o g f
  exact C.CharZeroIsAlgClosedCondition_6.isTranscendenceBasisEqTrdeg.trans (h _ R (σ + 1) N _ ξ (by omega) ⟨T, fun A u => (a A u).trans (by omega), rfl⟩ b c R gt)

end ProjectiveVarieties.L
