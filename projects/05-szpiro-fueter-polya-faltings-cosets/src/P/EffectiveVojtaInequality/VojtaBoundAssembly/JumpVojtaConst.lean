import P.EffectiveVojtaInequality.ModelProximityRelations.VojtaConst
import P.EffectiveVojtaInequality.VojtaBoundAssembly.ArithmeticEffectiveFormCondition
import P.EffectiveVojtaInequality.VojtaBoundAssembly.HliftHquot
import P.EffectiveVojtaInequality.VojtaBoundAssembly.LangCondition
import P.EffectiveVojtaInequality.VojtaBoundAssembly.LangCondition2
import P.EffectiveVojtaInequality.VojtaBoundAssembly.HquotAtTop2

namespace Arithmetic.VojtaEffective

open Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm

def jumpVojtaConst : ℕ → ℕ := jump vojtaConst

theorem valuationConditionVojtaConst : ValuationCondition vojtaConst :=
  (blockSizeAddLeAdd E.constantZero blockSize constantZeroInProof blockSizeInProof).1.valuationConditionEffectiveForm 7

theorem langInProof_14 : LangImpl.PairAlgebraicIndependentCondition_4 jumpVojtaConst (atSum jumpVojtaConst) := by
  have hH := (blockSizeAddLeAdd E.constantZero blockSize constantZeroInProof blockSizeInProof).1
  have hle : ∀ b, jump (jump^[3] (baseBound E.constantZero blockSize)) b ≤ vojtaConst b := by
    intro b
    rw [← Function.iterate_succ_apply' jump 3 (baseBound E.constantZero blockSize)]
    exact hH.jumpLeRoot 4 3 b
  have hS : LangImpl.PairAlgebraicIndependentCondition_2 vojtaConst :=
    LangImpl.jumpInProof_24 liftConditionHmonoHG finrankFinrankPos_3 Field.liftCondition_2 LangImpl.hliftHquot
      LangImpl.langCondition hH vojtaConst hle
  have hJImpl : ClosedConditionDimCondition (0 + 1) vojtaConst jumpVojtaConst := by
    refine ⟨valuationConditionVojtaConst, fun b => ?_⟩
    rw [zero_add, Function.iterate_one]
    exact le_of_eq (by unfold jumpVojtaConst; rfl)
  exact LangImpl.langCondition_10 vojtaConst jumpVojtaConst (ClosedConditionDimCondition.lift hJImpl) hS vojtaConstInProof_3

theorem taylorExpansion : AbcStatement.IsCMConditionCurvesCondition :=
  LangImpl.hquotAtTop _ _ langInProof_14

end Arithmetic.VojtaEffective
