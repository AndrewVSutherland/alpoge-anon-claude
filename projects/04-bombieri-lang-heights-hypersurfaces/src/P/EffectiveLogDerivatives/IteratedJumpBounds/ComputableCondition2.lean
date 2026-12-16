import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableCondition
import P.EffectiveVojtaInequality.ModelProximityRelations.ComputableConst

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

theorem computableCondition_81 : ComputableCondition_89 := by
  have h₀ : Computable fun b => ack (4 * b + 21) (b + 5) := computable₂_ack.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const 21)).to_comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp
  have all : ∀ i, Computable (jump^[i] fun b => ack (4 * b + 21) (b + 5)) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact computableConst _ ih
  exact all 10

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
