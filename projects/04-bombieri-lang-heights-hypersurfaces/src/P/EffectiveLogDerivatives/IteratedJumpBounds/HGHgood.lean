module
public import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableCondition
import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition12
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

theorem hGHgood : JumpConditionCondition_11 := by
  intro A hA G' hG'
  have hgood : ValuationCondition A := hA.1
  have hlift : Lift A G' := ⟨hgood, fun b => by
    have h := hgood.powLeJump (i := 1) (by norm_num) b
    rw [pow_one] at h
    exact h.trans (hG' b)⟩
  exact HeightTransferImpl.liftCondition_14 A G' hlift (hA.2.2.1 A fun _ => le_rfl).1.1

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
