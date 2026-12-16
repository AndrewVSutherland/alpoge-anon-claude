import P.EffectiveLogDerivatives.AckermannBounds.JumpBaseBoundCondition

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveLogDerivatives

theorem computableCondition_39 : ComputableCondition_54 := by
  unfold ComputableCondition_54
  have h : ackInProof = fun g => ack 13 (g + 5) := rfl
  rw [h]
  exact computable₂_ack.comp (Computable.const 13)
    (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
