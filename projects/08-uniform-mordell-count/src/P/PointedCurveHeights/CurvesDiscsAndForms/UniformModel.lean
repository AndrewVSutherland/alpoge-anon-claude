import P.DiophantineApplications.CurveDerivativeSizes.DegreeBound
import P.PointedCurveHeights.CurvesDiscsAndForms.CurveFunctionFieldsAndPlaces

namespace Arithmetic.SmoothCurve
open Corollaries.Curves Module NumberField Polynomial

def UniformModel (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 2 ≤ C.genus →
  G C.genus < ENat.card C.Point → ∃ (P : F[X][X]) (t y : C.field), IsModel P t y ∧ Corollaries.Curves.DegreeLe P (G C.genus) ∧
    height P ≤ G (C.genus + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem FunctionFieldGenusAndPoints.fieldEqCorollaries (w : FunctionFieldGenusAndPoints) {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) : IsCurveFunctionField F C.field ∧
    C.genus = Corollaries.Curves.functionFieldGenus F C.field ∧ ENat.card C.Point = (pointsImpl F C.field).encard := by
  obtain ⟨h, formsImpl, -, e, -⟩ := w F C
  exact ⟨h, congrArg (fun N : Submodule F _ => finrank F N) formsImpl, ENat.card_congr e⟩

theorem uniformPoints_111 (w : FunctionFieldGenusAndPoints) {G : ℕ → ℕ} (h : NumberFieldGenusCondition_2 G) : UniformPoints G := fun F _ _ C two => by
  obtain ⟨aevalEqAlgebraMap, gen, card⟩ := w.fieldEqCorollaries C
  rw [gen] at two ⊢
  exact card ▸ h F _ aevalEqAlgebraMap two

theorem twoMany (w : FunctionFieldGenusAndPoints) {G : ℕ → ℕ} (h : NumberFieldGenusCondition_4 G) : UniformModel G := fun F _ _ C two many => by
  obtain ⟨aevalEqAlgebraMap, gen, card⟩ := w.fieldEqCorollaries C
  rw [gen] at two many ⊢
  exact h F _ aevalEqAlgebraMap two (card ▸ many)

end Arithmetic.SmoothCurve
