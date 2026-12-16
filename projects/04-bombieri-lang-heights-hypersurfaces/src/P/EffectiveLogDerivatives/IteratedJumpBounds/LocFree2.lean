import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableCondition
import P.EffectiveLogDerivatives.IteratedJumpBounds.FinrankBound

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives mvPolynomialMatrix

theorem locFree : JumpConditionCondition_2 := by
  rintro A ⟨hA, -, loc, free⟩ G' hG'
  have k := Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.locInProof_2
  have s := Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.monoHGHsize
  have t := Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.levelAdjoin
  have h₃ := hA.valuationConditionEffectiveForm 3
  have pole : EtaleCoordinatesPrimesCondition (jump^[3] A)^[99 ^ (0 + 1)] :=
    t.pole s.mono k.ext k.maximalIdealEqLog s.level _ _ _ _ (jumpInProof_2 hA 0 fun _ => le_rfl) (loc _ fun _ => le_rfl).1.1
      (loc _ fun _ => le_rfl).2.1 (free _ fun _ => le_rfl) (jumpInProof_9 t hA loc)
  obtain ⟨⟨la, -⟩, va, -, -, -, -, -, -, -, -, -, -, -, cf, le, constantCoeffEqAdd⟩ := (arithmeticInProof_93 (jumpInProof_4 hA loc 3)).at h₃ (0 + 1)
  have top : ∀ b, jump (jump^[3] A) b ≤ G' b := fun b => by
    rw [← Function.iterate_succ_apply' jump 3 A]
    exact hG' b
  exact t.towerImpl s.mono _ _ (h₃.liftInProof_6 (0 + 1) fun b => (h₃.powLeJump (by norm_num) b).trans (top b)) la va cf
    le pole constantCoeffEqAdd

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
