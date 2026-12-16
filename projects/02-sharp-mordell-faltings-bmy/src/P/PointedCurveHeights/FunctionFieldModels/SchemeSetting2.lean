import P.PointedCurveHeights.FunctionFieldModels.SchemeSetting
import P.PointedCurveHeights.CurvesDiscsAndForms.PlaneModel

namespace Arithmetic.MilnorWood.Field

theorem schemeSetting_8 (m : ForAllDataFrameCondition_3) (n : PlaneCurves.IsDomainIsIntegrallyClosedCondition_2) (o : PlaneCurves.NumberFieldCondition_19) : SchemeSettingImpl := by
  intro F K _ _ _ _ g j pos hK ht
  obtain ⟨cardLeDistBound, ⟨C, hC, hd, e⟩, good⟩ := m F K g j pos hK ht
  refine ⟨⟨e ▸ n F g C pos (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit hC hd, cardLeDistBound⟩, fun w hw h => ?_⟩
  obtain ⟨O, D, μ, Φ, hO, hD, hd', hΦ, e'⟩ := good w h
  exact o F g _ w O D μ Φ pos hO hw hD hd' hΦ e'

end Arithmetic.MilnorWood.Field
