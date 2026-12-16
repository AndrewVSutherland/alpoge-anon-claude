import P.PointedCurveHeights.CurvesDiscsAndForms.Forms
import P.PointedCurveHeights.CurvesDiscsAndForms.PosExistsNatOneDivLt2
import P.PointedCurveHeights.CurvesDiscsAndForms.NestedBound
import P.PointedCurveHeights.CurvesDiscsAndForms.JumpGtAck
import P.EffectiveVojtaInequality.ModelProximityRelations.ComputableConst

namespace Arithmetic.MilnorWood
open V.EffectiveForm

theorem addEqJump (n : ℕ) : nestedBound (n + 1) = jump (nestedBound n) := Function.iterate_succ_apply' _ _ _

theorem pointHeightDiagonal : PointHeightDiagonal := by
  rw [PointHeightDiagonal, addEqJump 21, addEqJump 20]
  exact ⟨computableConst _ (computableConst _ Cone.computableGtAck), fun _ _ pos le =>
    GenusImpl.jumpInProof_15 CoversAndRothBounds.univIdentity_4 GenusImpl.PointedCurveCells.existsMvPolynomialAeval_3 GenusImpl.factorialConditionMonicCondition.1 GenusImpl.formsImpl
      GenusImpl.factorialConditionMonicCondition.2.1 Cone.valuationConditionGtAck (Cone.jumpGtAck_2 _ fun _ => le_rfl) pos le⟩

theorem evalTaylor : ArithmeticCondition_68 := GenusImpl.posExistsNatOneDivLt_2 CoversAndRothBounds.univIdentity_4 pointHeightDiagonal.2

end Arithmetic.MilnorWood
