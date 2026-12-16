import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech
import P.PointedCurveHeights.SmoothPlaneCurves.AlgebraMapIdentity
import P.PointedCurveHeights.SmoothPlaneCurves.HahnSeriesIdentity
import P.PointedCurveHeights.SmoothPlaneCurves.AlgebraMapIdentity2
import P.PointedCurveHeights.SmoothPlaneCurves.CoeffIdentity
import P.PointedCurveHeights.SmoothPlaneCurves.CoeffConditionIdentity

namespace Arithmetic.MilnorWood.PlaneCurves

theorem cellsCoeffIdentity : ArithmeticCondition_350 := by
  intro cells δ R _ G hG
  refine ⟨MonicEvalEvalCondition.hahnSeriesIdentity_4 δ G hG, fun x X ρ hX => ⟨fun y => SingleZeroMulEqSmulAdjoinEqTheory.iffSubalgebraAdjoinEq X y,
    fun R' _ φ => CrossApplyChooseOneRightTheory_2.tagTagIdentityGt hX R' φ, fun μ Φ hΦ => CrossApplyChooseOneRightTheory_2.coeffIdentity_190 hX hΦ,
    fun M c G' hG' => StepProofs.IsHomogeneousEvalCondition_3.PrimeCharPCondition_19.algebraMapIdentity_294 G G' x X ρ hX M c hG',
    fun hR hx hg X' ρ' hX' => ParamCrossApplyTheory.coeffConditionIdentity_5 cells hR hG hX hX' hx hg⟩⟩

end Arithmetic.MilnorWood.PlaneCurves
