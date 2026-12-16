module
public import P.EffectiveLogDerivatives.IteratedJumpBounds.LangCondition
public import P.EffectiveVojtaInequality.SizedFunctionFields.IndepCardLeOfInjective
public import P.EffectiveVojtaInequality.SizedFunctionFields.LiftCondition9
public import P.EffectiveVojtaInequality.SizedFunctionFields.FinrankFinrankPos

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm

namespace ArithmeticVariantsCondition_43

theorem liftJump_5 {G : ℕ → ℕ} (hG : ValuationCondition G) (i : ℕ) : Lift (jump^[i] G) (jump^[i + 1] G) := by
  refine ⟨hG.valuationConditionEffectiveForm i, fun b => ?_⟩
  have h : (jump^[i] G)^[99] b ≤ jump (jump^[i] G) b := by
    simpa using (hG.valuationConditionEffectiveForm i).powLeJump (i := 1) (by norm_num) b
  rw [Function.iterate_succ_apply' jump i G]
  exact h

theorem liftJump {G G' : ℕ → ℕ} (hG : ValuationCondition G) (i : ℕ) (h : ∀ b, jump^[i + 1] G b ≤ G' b) :
    Lift (jump^[i] G) G' :=
  ⟨hG.valuationConditionEffectiveForm i, fun b => ((liftJump_5 hG i).2 b).trans (h b)⟩

end ArithmeticVariantsCondition_43

open ArithmeticVariantsCondition_43 in
theorem hGJump (size : ModelConditionCondition_7) (all : ArithmeticVariantsCondition_13) : ArithmeticVariantsCondition_43 := by
  intro G hG hC G' hG'
  have hS : ∀ i, SizeCalculus.ModelCondition (jump^[i + 3] G) := fun i =>
    size G hG hC _ fun b => by simpa [Nat.add_comm] using hG.jumpLeRoot 3 i b
  have hQ : NumberFieldQuotOfSizeCondition (jump^[6] G) := finrankFinrankPos_3 _ _ (liftJump_5 hG 5)
  have hR : Field.FamGenCondition_2 (jump^[7] G) :=
    Field.liftCondition _ _ (liftJump_5 hG 6) (hS 3) hQ
  exact HeightBounds.indepCardLeOfInjective _ _ (liftJump hG 7 hG') (hS 4) hR (all G hG hC _ fun _ => le_rfl).1

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
