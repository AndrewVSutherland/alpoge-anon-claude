import P.BombieriLangHeights.DivisorialModels.FramesCone
import P.EffectiveFunctionFields.SpecialisationHeights.Filter
import P.EffectiveFunctionFields.DivisorialForms.Filter
import P.EffectiveLogDerivatives.IteratedJumpBounds.HconstJumpBaseHG
import P.EffectiveVojtaInequality.ModelProximityRelations.ComputableConst

namespace Arithmetic.MilnorWood.Cone
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory

theorem jumpIdentity_4 : (jump^[20] fun b => ack (4 * b + 21) (b + 5)) = jump^[10] jumpAck := by
  rw [jumpAck, ← Function.iterate_add_apply]

theorem valuationConditionGtAck : ValuationCondition (jump^[20] fun b => ack (4 * b + 21) (b + 5)) := by
  rw [jumpIdentity_4]
  exact hconstJumpBaseHG.1.valuationConditionEffectiveForm 10

theorem computableGtAck : Computable (jump^[20] fun b => ack (4 * b + 21) (b + 5)) := by
  have all : ∀ G : ℕ → ℕ, Computable G → ∀ i, Computable (jump^[i] G) := fun G hG i => by
    induction i with
    | zero => exact hG
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact computableConst _ ih
  rw [jumpIdentity_4]
  exact all _ hconstJumpBaseHG.2.1 10

theorem jumpGtAck_2 : ChainLiftValidData (jump^[20] fun b => ack (4 * b + 21) (b + 5)) SystemCondition := by
  rw [jumpIdentity_4]
  exact jumpInProof_12 TupleHeightInequality.filterInProof_2 filterInProof_2 hconstJumpBaseHG.1 (fun _ => le_rfl)
    (hconstJumpBaseHG.2.2 _ fun _ => le_rfl).all.1

end Arithmetic.MilnorWood.Cone
