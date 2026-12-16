module
public import P.EffectiveLogDerivatives.IteratedJumpBounds.LangCondition
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.LangCondition2
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.LangCondition3
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.HliftHquot
public import P.EffectiveVojtaInequality.SizedFunctionFields.LiftCondition
public import P.EffectiveVojtaInequality.SizedFunctionFields.FinrankFinrankPos
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.BoundedDegreeImpl.ExplicitInequalitiesImpl

namespace LangCondition_9

theorem liftJump {G H : ℕ → ℕ} (hG : ValuationCondition G) (j : ℕ) (hH : ∀ b, jump^[j + 1] G b ≤ H b) :
    Lift (jump^[j] G) H := by
  refine ⟨hG.valuationConditionEffectiveForm j, fun b => ?_⟩
  have h := (hG.valuationConditionEffectiveForm j).powLeJump (i := 1) (by norm_num) b
  rw [pow_one] at h
  rw [Function.iterate_succ_apply'] at hH
  exact h.trans (hH b)

end LangCondition_9

open LangCondition_9 in
theorem langCondition_18 (size : ModelConditionCondition_7) (all : ArithmeticVariantsCondition_13) : LangCondition_9 := by
  intro G hG hC G' hG'
  have hJumpEqSize : SizeCalculus.ModelCondition (jump^[5] G) := size G hG hC _ fun b => hG.jumpLeRoot 3 2 b
  have hJumpEqSize_2 : SizeCalculus.ModelCondition (jump^[6] G) := size G hG hC _ fun b => hG.jumpLeRoot 3 3 b
  have point : Field.FamGenCondition (jump^[6] G) := Field.liftCondition_2 _ _ (liftJump hG 5 fun _ => le_rfl) hJumpEqSize
  have quot : NumberFieldQuotOfSizeCondition (jump^[5] G) := finrankFinrankPos_3 _ _ (liftJump hG 4 fun _ => le_rfl)
  have root : LangImpl.NumberFieldPolynomialCondition (jump^[6] G) := hliftHquot _ _ (liftJump hG 5 fun _ => le_rfl) quot
  have sections : LangImpl.PairAlgebraicIndependentCondition_2 (jump^[7] G) :=
    langCondition _ _ (liftJump hG 6 fun _ => le_rfl) hJumpEqSize_2 point root
  have impArithmeticGt : AbcStatementPairCondition (jump^[7] G) (atSum (jump^[7] G)) := (all G hG hC _ fun _ => le_rfl).2.2.2.2.2
  exact langCondition_10 _ _ (liftJump hG 7 hG') sections impArithmeticGt

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
