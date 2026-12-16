import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableCondition
import P.EffectiveVojtaInequality.UltrafilterFrames.RankOneBracket
import P.EffectiveLogDerivatives.IteratedJumpBounds.FinrankBound

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives TopologicalSpaceENNRealCondition

namespace JumpConditionCondition_5

private theorem localInProof_9 {A : ℕ → ℕ} (hA : ValuationConditionLocalCondition A) {n : ℕ} (hn : 0 < n) : LocalImpl A^[n] :=
  hA.2.2.1 _ fun _ => hA.1.powLeSize (i := 1) hn le_rfl

end JumpConditionCondition_5

open JumpConditionCondition_5 in
theorem hGKernel : JumpConditionCondition_5 := by
  intro A hA G' hG'
  have hG := hA.1
  have ke : NumberFieldMvPolynomialCondition_40 A^[99 ^ 1] :=
    WronskianSimpleTheory.monoHGHsize.kernel _ _ (hG.liftInProof_6 0 fun _ => le_rfl) (localInProof_9 hA (by positivity)).1.2.2.1
  have erImpl : NumberFieldMvPolynomialCondition_41 A^[99 ^ 2] :=
    WronskianSimpleTheory.monoHGHsize.relative _ _ (hG.liftInProof_6 1 fun _ => le_rfl) ke
  exact WronskianSimpleTheory.monoHGHsize.push WronskianSimpleTheory.locInProof_2.mulIdentity_31 WronskianSimpleTheory.locInProof_2.expansion _ _
    (hG.liftInProof_6 2 fun b => (hG.powLeJump (i := 3) (by norm_num) b).trans (hG' b))
    (localInProof_9 hA (by positivity)).1.1 (localInProof_9 hA (by positivity)).2.1 erImpl

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
