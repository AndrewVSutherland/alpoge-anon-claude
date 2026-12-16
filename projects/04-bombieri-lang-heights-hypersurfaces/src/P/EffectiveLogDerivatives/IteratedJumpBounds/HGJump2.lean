import P.EffectiveLogDerivatives.IteratedJumpBounds.LangCondition
import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableFinrankBound
import P.EffectiveVojtaInequality.ModelProximityRelations.VojtaConst

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.VojtaEffective

private theorem liftHeightDualCondition : ModelConditionCondition_6 :=
  liftHeight_2 DerivationCharZeroTheory.dualCondition DerivationCharZeroTheory.mvPolynomialAeval DerivationCharZeroTheory.intermediateFieldAdjoin
    (DerivationCharZeroTheory.placeMatrix dualLocInjectiveAeval) DerivationCharZeroTheory.matrixElim_2 MvPolynomialPolynomialRootClsData.leRflMatrix
    MvPolynomialPolynomialRootClsData.unfoldMvPolynomial MvPolynomialPolynomialRootClsData.unfoldHunit MvPolynomialPolynomialRootClsData.mvPolynomialAeval_6
    CharZeroCondition.absoluteValueLogMax finrankFinrankPos_3 hcardAeval Field.ringHomKer Field.aevalIff_11
    Field.hGGHcard Field.hzeroDerivation Field.liftCondition_2 Field.liftCondition
    Field.liftCondition_10 Field.liftCondition_3 Field.liftCondition_8 Field.liftCondition_12
    Field.liftCondition_11 Field.hGGBGt Field.liftCondition_6 Field.liftCondition_5
    Field.liftCondition_7 Field.compareBGt Field.basisBGt

private theorem stepFinal_2 : ModelConditionCondition_8 :=
  PrimeCharPCondition.stepFinal iterateSuccPos PrimeCharPCondition.arithmeticInProof_12 PrimeCharPCondition.levelHcard

private theorem liftHeightDualCondition_2 : ModelConditionCondition_4 :=
  liftHeight DerivationCharZeroTheory.dualCondition DerivationCharZeroTheory.intermediateFieldAdjoin CharZeroCondition.finitePlaceUniv valuationInProof.hzeroSingle
    PairForm.neIffCastNeZero PairForm.finrankIdentityFinitePlace finrankFinrankPos_3 hcardAeval Field.liftCondition_2
    Field.liftCondition HeightBounds.liftCondition_9 HeightBounds.liftCondition_15 HeightBounds.leadGcongr
    HeightBounds.hGGLead HeightBounds.eulerQuot HeightBounds.isEmptyInr HeightBounds.systemHomogeneous HeightBounds.liftCondition_21
    HeightBounds.liftCondition_42 HeightBounds.liftCondition_13 HeightBounds.liftCondition_17 HeightBounds.liftCondition_18
    HeightBounds.indepCardLeOfInjective HeightBounds.algOfSizePowBound HeightBounds.addBoundInr HeightBounds.arithmeticEffectiveForm_4

theorem hGJump_4 : ArithmeticVariantsCondition_13 := by
  intro G h₀ hc G' hG'
  have up : ∀ i j, ClosedConditionDimCondition i G (jump^[i + j] G) := (iterateSuccPos _ h₀).2.2.2.2.2.2.2.2.2.1
  have good : ∀ i, ValuationCondition (jump^[i] G) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (iterateSuccPos _ ih).2.2.1
  have mid : ∀ i j, ClosedConditionDimCondition j (jump^[i] G) (jump^[j + i] G) := fun i j =>
    ⟨good i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : MvPolynomialCardCondition_22 (jump^[4] G) :=
    liftHeightDualCondition _ _ (mid 3 1) (fun _ h => Arithmetic.VojtaEffective.liftConditionHmonoHG _ _ ⟨h₀, h⟩) fun _ h => WronskianSimpleTheory.jumpLiftMvPolynomial _ _ ⟨h₀, h⟩ hc
  have hn : NumberFieldCardCondition_2 (jump^[4] G) :=
    cutUniv _ _ ((iterateSuccPos _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ (up 1 3)).1
  have top : ClosedConditionDimCondition 1 (jump^[6] G) G' :=
    ⟨good 6, fun b => by rw [← Function.iterate_add_apply]; exact hG' b⟩
  exact liftHeightDualCondition_2 _ _ top (fun _ h => Arithmetic.VojtaEffective.liftConditionHmonoHG _ _ ⟨h₀, fun b => ((up 3 3).2 b).trans (h b)⟩)
    fun _ h => stepFinal_2 _ _ ⟨good 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
