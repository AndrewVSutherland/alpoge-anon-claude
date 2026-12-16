import P.EffectiveLogDerivatives.AckermannBounds.VojtaBoundBlockSize
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

namespace Arithmetic.AckermannBounds.FamAlgOfSizeCondition_4
open Arithmetic.V.EffectiveForm

def existsSubalgebraAlgebraicIndependent (b : ℕ) : ℕ := (b + 2) ^ (b + 2)

theorem valuationCondition_20 : ValuationCondition existsSubalgebraAlgebraicIndependent := ⟨fun _ _ h => (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _).trans
  (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.add_le_add_right h 2)), fun _ => le_rfl⟩

theorem jumpLeRoot (i b : ℕ) : jump^[i] existsSubalgebraAlgebraicIndependent b ≤ _root_.ack (4 + i + 1) (b + 5) :=
  add_comm b 5 ▸ (jumpLeAck (fun b => (Nat.le_add_right _ _).trans (baseBoundLeAck b)) i b).trans
    (ackBound_8 _ 5 b)

end Arithmetic.AckermannBounds.FamAlgOfSizeCondition_4
