import P.DiophantineApplications.CurveAndDistanceBounds.UniformBounds
import P.PointedCurveHeights.CurvesAndFunctionFields.SzpiroCount

namespace Arithmetic.SmoothCurve
open Corollaries.Curves Module NumberField Polynomial

theorem fieldEqCorollaries_2 {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) : IsCurveFunctionField F C.field ∧
    C.genus = Corollaries.Curves.functionFieldGenus F C.field ∧ ENat.card C.Point = (pointsImpl F C.field).encard := by
  obtain ⟨h, formsImpl, -, e, -⟩ := functionFieldGenusAndPoints F C
  exact ⟨h, congrArg (fun N : Submodule F _ => finrank F N) formsImpl, ENat.card_congr e⟩

theorem uniformPoints_224 {G : ℕ → ℕ} (h : NumberFieldGenusCondition_2 G) : UniformPoints G := fun F _ _ C two => by
  obtain ⟨aevalEqAlgebraMap, gen, card⟩ := fieldEqCorollaries_2 C
  rw [gen] at two ⊢
  exact card ▸ h F _ aevalEqAlgebraMap two

theorem uniformPoints_ack : UniformPoints fun b => ack 11 (b + 5) := uniformPoints_224 CurveAndDistanceBounds.ackGt_7

end Arithmetic.SmoothCurve
