import P.PointedCurveHeights.FunctionFieldModels.Filter2
import P.PointedCurveHeights.FunctionFieldModels.SchemeSetting2
import P.PointedCurveHeights.FunctionFieldModels.EvalReflect
import P.PointedCurveHeights.SmoothPlaneCurves.FactorialConditionMonicCondition

namespace Arithmetic.MilnorWood
open GenusImpl.NormalForms (framePre)

theorem Field.placeDistinct : Field.SchemeSettingImpl :=
  Field.schemeSetting_8 (Field.filterInProof_2.top framePre CoversAndRothBounds.univIdentity_4).1 (PlaneCurves.filterInProof_2.pointedInProof framePre)
    (PlaneCurves.filterInProof_2.powOneAlgebraMap framePre (PlaneCurves.filterInProof_2.pointedInProof framePre))

theorem factorialInProof_180 (s g : ℕ) (pos : 0 < g) (le : g ≤ s) :
    NumberFieldFinitePlaceCondition_25 g s (1 / (s + 1)) (nestedBound 22 s + 4 * s + 2 * s * ((4 * g + 2) ^ 4).factorial) :=
  (Field.filterInProof_2.top framePre CoversAndRothBounds.univIdentity_4).2 Field.placeDistinct g s _ _ pos (by positivity)
    (div_le_one_of_le₀ (by linarith [s.cast_nonneg (α := ℝ)]) (by positivity)) (evalReflect s g pos le)

end Arithmetic.MilnorWood
