module
public import P.EffectiveLogDerivatives.IteratedJumpBounds.LangCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveVojtaInequality.SizedFunctionFields.FinrankFinrankPos
public import P.EffectiveVojtaInequality.ModelProximityRelations.LiftCondition13

public section

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm

namespace ArithmeticVariantsCondition_51

theorem liftJump_4 {G : ℕ → ℕ} (hG : ValuationCondition G) : Lift G (jump^[7] G) := by
  refine ⟨hG, fun b => ?_⟩
  have h := hG.powLeJump (i := 1) (by norm_num) b
  rw [pow_one] at h
  exact h.trans (hG.jumpLeRoot 1 6 b)

theorem jumpBound_8 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) :
    (jump^[7] G)^[99] b ≤ jump^[8] G b := by
  have h := (hG.valuationConditionEffectiveForm 7).powLeJump (i := 1) (by norm_num) b
  rw [pow_one] at h
  rwa [Function.iterate_succ_apply' jump 7 G]

end ArithmeticVariantsCondition_51

open ArithmeticVariantsCondition_51 in
theorem hGJump_3 (all : ArithmeticVariantsCondition_13) : ArithmeticVariantsCondition_51 := by
  intro G hG hc G' hG'
  exact HeightBounds.liftCondition_15 (jump^[7] G) G'
    ⟨hG.valuationConditionEffectiveForm 7, fun b => (jumpBound_8 hG b).trans (hG' b)⟩
    (finrankFinrankPos_3 G _ (liftJump_4 hG)) (all G hG hc _ fun _ => le_rfl).1

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
