import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.TrdegIntermediateFields.LeOfAddLeLeftMonotone
set_option autoImplicit false
namespace UniformPoints.RepeatLeOfAddLeLeftTheory.C
theorem mono {v : Prop} {n B B' : ℕ} (h : UniformPoints.C.CardCondition v n B) (l : B ≤ B') : UniformPoints.C.CardCondition v n B' := by
  repeat intro _
  refine Exists.imp (fun m a => ⟨a.1.trans l, a.2⟩) (?_ : ∃ m ≤ B, _)
  apply h <;> assumption
theorem all (uniformPoints_56 : UniformPoints.C.MonotoneCardConditionCondition) (mulIdentity_190 : UniformPoints.C.CardConditionSubringCondition) : UniformPoints.C.ModelSpecCondition_3 := fun n => mono (adjoinEqTop (fun n b m z h => mulIdentity_190 _ _ (uniformPoints_56 n b m z h)) n) (sumLeCard n)
end UniformPoints.RepeatLeOfAddLeLeftTheory.C
