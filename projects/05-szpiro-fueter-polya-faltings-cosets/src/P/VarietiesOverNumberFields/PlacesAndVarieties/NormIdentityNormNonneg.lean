module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.LiftCondition
public import P.VarietiesOverNumberFields.PlacesAndVarieties.NormLeBound
public import P.VarietiesOverNumberFields.PlacesAndVarieties.LogBound
public import P.VarietiesOverNumberFields.PlacesAndVarieties.PlaceEqFinrank
public import P.VarietiesOverNumberFields.PlacesAndVarieties.HeightEqPlace

@[expose] public section

namespace Arithmetic.CompleteVarieties

theorem normIdentityNormNonneg : NumberFieldPlaceCondition := by
  intro F _ _
  exact ⟨fun w x y => ⟨NumberFieldPlaceCondition.normIdentity_13 w x y, NumberFieldPlaceCondition.normIdentity_38 w x, NumberFieldPlaceCondition.normNonneg w x,
      NumberFieldPlaceCondition.normIff_4 w x, NumberFieldPlaceCondition.normLeBound w x y⟩,
    fun w N N' => ⟨NumberFieldPlaceCondition.oneLeBound w N, NumberFieldPlaceCondition.boundIdentity_2 w N N', NumberFieldPlaceCondition.logNonneg_3 w,
      NumberFieldPlaceCondition.logBound_332 w N⟩,
    fun _ hx => ⟨NumberFieldPlaceCondition.placeDistinct_5 hx, NumberFieldPlaceCondition.placeEqZero_2 hx⟩, NumberFieldPlaceCondition.placeEqFinrank,
    fun _ _ _ hx => NumberFieldPlaceCondition.heightEqPlace hx⟩

end Arithmetic.CompleteVarieties
