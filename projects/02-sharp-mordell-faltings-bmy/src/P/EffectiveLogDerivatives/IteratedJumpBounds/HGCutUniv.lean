module
public import P.EffectiveLogDerivatives.IteratedJumpBounds.LangCondition
import P.EffectiveVojtaInequality.ModelProximityRelations.CutUniv

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm

theorem hGCutUniv : ArithmeticVariantsCondition_34 := by
  intro G hG _ G' hG'
  refine cutUniv G G' ⟨hG, fun b => ?_⟩
  have h₁ : G^[99 ^ 1] b ≤ jump G b := hG.powLeJump (by norm_num) b
  rw [pow_one] at h₁
  exact h₁.trans ((hG.jumpLeRoot 1 7 b).trans (hG' b))

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
