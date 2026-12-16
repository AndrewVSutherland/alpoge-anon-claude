import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.UncountableBaseFields.UniformPoints

set_option autoImplicit false
namespace UniformPoints.SupOfLeRightSupOfLeLeftTheory.W

theorem uniformPoints_23 : UniformPoints.W.RangeInsertCondition := by
  unfold UniformPoints.W.RangeInsertCondition UniformBounds.CharZeroCondition_5
  intro k K _ _ _ _ ι κ _ _ z x c c'
  exact ⟨uniformPoints_153 z x, fun h => ⟨uniformPoints_129 h, uniformPoints_139 h, fun μ _ w hw => uniformPoints_144 h hw⟩, uniformPointsGtProd, fun a b ha hb => uniformPoints_97 ha hb⟩

end UniformPoints.SupOfLeRightSupOfLeLeftTheory.W
