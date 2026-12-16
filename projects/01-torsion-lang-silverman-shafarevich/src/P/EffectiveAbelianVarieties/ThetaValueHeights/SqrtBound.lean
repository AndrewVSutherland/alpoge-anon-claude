import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.ThetaValueHeights.JumpBound
import P.EffectiveAbelianVarieties.ThetaValueHeights.Computable

namespace ExplicitAbelianVarieties.ThetaHeights

open ExplicitAbelianVarieties.ClosedImpl

theorem sqrtBound : PairFilterLogUpdateCommData := fun e C => ⟨PairFilterLogUpdateCommData.computableInProof_48, fun G hG he hC g d => by
  have : IterateClass (jump G) C := ⟨fun n d => (hC n d).trans (hG.xLeJump _)⟩
  have : BoundCondition (jump G) e := @IterateClass.bound _ e ⟨he⟩ hG
  have key := PairFilterLogUpdateCommData.jumpBound (E := e) (C := C) hG.jumpImpl g d
  rw [Function.iterate_succ_apply']
  exact key.trans (hG.jumpImpl.jumpImpl.xLeJump _)⟩

end ExplicitAbelianVarieties.ThetaHeights
