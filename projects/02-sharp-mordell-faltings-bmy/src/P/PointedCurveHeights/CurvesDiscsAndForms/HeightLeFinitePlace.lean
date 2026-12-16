import P.PointedCurveHeights.SmoothPlaneCurves.FactorialConditionMonicCondition
import P.PointedCurveHeights.CurvesDiscsAndForms.ThreeExistsNatOneDivLt
import P.PointedCurveHeights.CurvesDiscsAndForms.MvPolynomialIsHomogeneousCondition
import P.PointedCurveHeights.CurvesDiscsAndForms.EvalTaylor

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic.MilnorWood
open V.EffectiveForm

theorem goodValuationCondition : ComputableCondition_102 := by
  have good : ValuationCondition (nestedBound 22) := by
    rw [addEqJump 21, addEqJump 20]
    exact Cone.valuationConditionGtAck.jumpImpl.jumpImpl
  rw [ComputableCondition_102, addEqJump 22]
  exact ⟨computableConst _ pointHeightDiagonal.1, fun _ _ three le =>
    PlaneCurves.jumpInProof_23 PlaneCurves.factorialConditionMonicCondition.2.2.1 good pointHeightDiagonal.2 three le⟩

theorem arithmeticCondition_153 : ArithmeticCondition_103 := PlaneCurves.threeExistsNatOneDivLt goodValuationCondition.2

theorem expInProof_115 (s δ : ℕ) (three : 3 ≤ δ) (le : δ ≤ s) :
    MvPolynomialIsHomogeneousCondition_83 δ (1 / (s + 1)) (Real.exp (nestedBound 23 s)) :=
  expInProof_85 three (by omega) (by positivity) (goodValuationCondition.2 s δ three le)

theorem grpProper_2 : NumberFieldCondition_18 := PlaneCurves.factorialConditionMonicCondition.2.2.2.2

theorem heightLeFinitePlace (s g : ℕ) (pos : 0 < g) (le : g ≤ s) (F : Type) [Field F] [NumberField F] (hF : finrank ℚ F ≤ s)
    (A : Subalgebra F F⸨X⸩) (hA : IsPointedCurve g A) : HeightLe g A ((1 + 1 / (s + 1)) *
      (primeSum {w : FinitePlace F | ¬ GoodReduction g A w.1} + Real.log |(discr F : ℝ)|) + nestedBound 22 s) := by
  have fin := grpProper_2 F g A pos hA
  have h := pointHeightDiagonal.2 s g pos le F hF A fin.toFinset hA fun w hw =>
    not_not.1 fun supportLeLog => hw (fin.mem_toFinset.2 supportLeLog)
  rwa [fin.coe_toFinset] at h

end Arithmetic.MilnorWood
