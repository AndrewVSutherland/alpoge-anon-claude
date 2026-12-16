import P.ShafarevichVarieties.FlatIntegralModels.CutOutInWeight
import P.ShafarevichVarieties.FlatIntegralModels.IsLePderiv

open SmoothHypersurfaces.EffectiveFormImpl
namespace ProjectiveVarieties.W

theorem computableConstMap : CramerGeneratesSolutionsGlobalData → PrimrecFactorialCondition → CharZeroTotalDegreeCondition := fun _ e =>
  ⟨fun σ => (σ * σ + 1) ^ σ, ((e _ _).2 ((e _ _).2 ((e _ _).2 Computable.id Computable.id).2.1 (Computable.const 1)).1 Computable.id).2.2.1,
    fun σ c h _ _ _ _ _ _ G x t => uniformPointsIffValuationSubring.rangeEqIdeal σ ((Fintype.card_fin c).trans_le h) G x t⟩
end ProjectiveVarieties.W
