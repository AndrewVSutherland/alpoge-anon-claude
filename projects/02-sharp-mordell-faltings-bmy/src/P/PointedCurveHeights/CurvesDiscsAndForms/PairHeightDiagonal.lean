import P.PointedCurveHeights.CurvesDiscsAndForms.ValuationConditionEffectiveForm
import P.PointedCurveHeights.CurvesDiscsAndForms.PosExistsNatOneDivLt
import P.PointedCurveHeights.CurvesDiscsAndForms.Descends
import P.PointedCurveHeights.CurvesDiscsAndForms.JumpGtAck

namespace Arithmetic.MilnorWood
open V.EffectiveForm MarkedCurves.EqnLocallyOpensToBaseData

theorem pairHeightDiagonal : PairHeightDiagonal := by
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[23] G = f (f (f (f^[20] G))) := fun _ _ => rfl
  have h := Cone.valuationConditionGtAck.jumpImpl.jumpImpl
  rw [PairHeightDiagonal, nestedBound, three]
  exact ⟨computableConst _ (computableConst _ (computableConst _ Cone.computableGtAck)),
    posSums CoversAndRothBounds.univIdentity_4 descendsImpl ⟨h, h.powLeJump (i := 1) (by norm_num)⟩
      (MarkedCurves.valuationConditionEffectiveForm _ Cone.valuationConditionGtAck (Cone.jumpGtAck_2 _ fun _ => le_rfl))⟩

theorem univIdentityComputableCondition : ArithmeticCondition_334 := (posExistsNatOneDivLt CoversAndRothBounds.univIdentity_4 pairHeightDiagonal.2).1

theorem univIdentityComputableCondition_2 : ArithmeticCondition_259 := (posExistsNatOneDivLt CoversAndRothBounds.univIdentity_4 pairHeightDiagonal.2).2

end Arithmetic.MilnorWood
