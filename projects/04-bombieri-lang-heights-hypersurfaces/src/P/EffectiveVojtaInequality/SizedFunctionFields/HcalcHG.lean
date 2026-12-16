module
public import P.EffectiveLogDerivatives.IteratedJumpBounds.LangCondition
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Arithmetic2
public import P.EffectiveVojtaInequality.SizedFunctionFields.HGGHcard
public import P.EffectiveVojtaInequality.SizedFunctionFields.RingHomKer
public import P.EffectiveVojtaInequality.SizedFunctionFields.AevalIff

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm

namespace ArithmeticVariantsCondition_45

private theorem jumpBound_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) :
    (jump^[3] G)^[99] b ≤ jump^[8] G b := by
  have h := (hG.valuationConditionEffectiveForm 3).powLeJump (i := 1) (by norm_num) b
  rw [pow_one, ← Function.iterate_succ_apply' jump 3 G] at h
  exact h.trans (hG.jumpLeRoot 4 4 b)

end ArithmeticVariantsCondition_45

theorem hcalcHG (size : ModelConditionCondition_7) : ArithmeticVariantsCondition_45 := by
  intro G hG hcalc G' hG'
  exact Field.hGGHcard Arithmetic.V.DerivationCharZeroTheory.dualCondition Field.ringHomKer Field.aevalIff_11 (jump^[3] G) G'
    ⟨hG.valuationConditionEffectiveForm 3, fun b => (ArithmeticVariantsCondition_45.jumpBound_3 hG b).trans (hG' b)⟩
    (size G hG hcalc _ fun _ => le_rfl)

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
