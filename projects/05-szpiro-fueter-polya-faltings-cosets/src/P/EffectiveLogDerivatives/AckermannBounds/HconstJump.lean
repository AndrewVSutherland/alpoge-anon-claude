import P.EffectiveLogDerivatives.AckermannBounds.JumpBaseBoundCondition
import P.EffectiveLogDerivatives.IteratedJumpBounds.LangCondition
import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableCondition
import P.EffectiveVojtaInequality.HeightBounds.EulerQuot
import P.EffectiveVojtaInequality.HeightBounds.IsEmptyInrSubsingleton
import P.EffectiveLogDerivatives.AckermannBounds.SystemHomogeneous
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveVojtaInequality.ModelProximityRelations.BlockSizeAddLeAdd
import P.EffectiveVojtaInequality.RestrictionOfScalars.AbcStatementComputableRelativeAbc
import P.EffectiveVojtaInequality.RestrictionOfScalars.BlockSize2

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.E Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

theorem jumpInProof_38 {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop} (hG : ValuationCondition G) {k n : ℕ} (hk : k ≤ n)
    (h : ChainLiftValidData (jump^[k] G) P) : ChainLiftValidData (jump^[n] G) P := fun G' h' => h G' fun b => by
  have := hG.jumpLeRoot k (n - k) b
  rw [Nat.add_sub_cancel' hk] at this
  exact this.trans (h' b)

theorem goodHG (gate : ArithmeticVariantsCondition_40) (existsLift : ArithmeticVariantsCondition_55) (all : ArithmeticVariantsCondition_13)
    (quot : ArithmeticVariantsCondition_51) (field : ArithmeticVariantsCondition_43) (product : ArithmeticVariantsCondition_54) (next : ArithmeticVariantsCondition_34)
    (intermediateFieldAdjoin_5 : ArithmeticVariantsCondition_45) (zero : ArithmeticVariantsCondition_48) (formsImpl : ArithmeticVariantsCondition_39) (maximalIdealEqLog : ArithmeticVariantsCondition_37)
    (mvPolynomialInProof_49 : ArithmeticVariantsCondition_53) (root : LangCondition_19) (lang : LangCondition_9) (good : ValuationConditionCondition_17)
    (computablePredGtPrime : ComputableCondition_54) (le : JumpBaseBoundCondition) : ValuationConditionAckCondition := by
  refine ⟨good, computablePredGtPrime, fun G' hG' => ?_⟩
  obtain ⟨h₀, hc⟩ := blockSizeAddLeAdd constantZero blockSize constantZeroInProof blockSizeInProof
  have above : ∀ b, jump^[8] (baseBound constantZero blockSize) b ≤ G' b := fun b => (le b).trans (hG' b)
  generalize baseBound constantZero blockSize = G at h₀ hc above
  have hLang : ∀ {k : ℕ} {P : (ℕ → ℕ) → Prop}, ValuationConditionCardCondition k P → k ≤ 8 → P G' := fun hP hk =>
    jumpInProof_38 h₀ hk (hP G h₀ hc) G' above
  exact ⟨hLang existsLift (by norm_num), hLang all (by norm_num), hLang quot le_rfl, hLang field le_rfl, hLang gate (by norm_num),
    hLang product le_rfl, hLang next le_rfl, hLang intermediateFieldAdjoin_5 le_rfl, hLang zero le_rfl, hLang formsImpl le_rfl, hLang maximalIdealEqLog le_rfl,
    hLang mvPolynomialInProof_49 le_rfl, hLang root le_rfl, hLang lang le_rfl⟩

theorem blocksQuot (mono : ArithmeticVariantsCondition_32) : ValuationLiftCondition := by
  intro blocks G G' hL quot maximalIdealEqLog mvPolynomialInProof_49 d
  have hN := Arithmetic.Variants.ExplicitInequalities.PderivCondition.eulerQuot_2 blocks G G^[99] ⟨hL.1, fun _ => le_rfl⟩ quot maximalIdealEqLog
    mvPolynomialInProof_49
  exact mono d _ _ _ _ (fun n => hL.2 (n + d)) (fun n => hL.2 (n + d))
    (Arithmetic.Variants.ExplicitInequalities.PderivCondition.systemHomogeneous_2 Arithmetic.Variants.ExplicitInequalities.PderivCondition.isEmptyInrSubsingleton _ d
      (hL.1.iterate (by norm_num)) hN)

theorem hconstJump (base : AckCondition_8) (computablePredGtPrime : ComputableCondition_89) (adjoin : JumpConditionValuationCondition)
    (pole : JumpConditionCondition_14) (towerImpl : JumpConditionCondition_2) (all : JumpConditionCondition) (quot : JumpConditionCondition_8)
    (field : JumpConditionCondition_3) (algebraicIndependentIdentity : JumpConditionCondition_12) (lang : JumpConditionLangCondition) (hcardToFinset : JumpConditionCondition_10)
    (root : JumpConditionCondition_11) (minpoly : JumpConditionCondition_9) (transfer : JumpConditionCondition_13) (kernel : JumpConditionCondition_4)
    (relative : JumpConditionCondition_7) (push : JumpConditionCondition_5) : ValuationConditionJumpAckCondition := by
  have hconst : jumpAck = jump^[10] ackInProof_4 := rfl
  refine ⟨hconst ▸ base.1.valuationConditionEffectiveForm 10, computablePredGtPrime, ?_⟩
  rw [hconst]
  have hA : ValuationConditionLocalCondition ackInProof_4 := base
  generalize ackInProof_4 = A at hA
  intro G hG
  have hJumpCondition : ∀ {k : ℕ} {P : (ℕ → ℕ) → Prop}, JumpCondition k P → k ≤ 10 → P G := fun hP hk =>
    jumpInProof_38 hA.1 hk (hP A hA) G hG
  have quotientCarrier : ∀ {P : (ℕ → ℕ) → Prop}, ChainLiftValidData A P → P G := fun hP =>
    jumpInProof_38 (k := 0) hA.1 (Nat.zero_le 10) hP G hG
  exact ⟨quotientCarrier hA.2.1, quotientCarrier hA.2.2.1, hJumpCondition adjoin (by norm_num), quotientCarrier hA.2.2.2, hJumpCondition pole (by norm_num),
    hJumpCondition towerImpl (by norm_num), hJumpCondition all (by norm_num), hJumpCondition quot le_rfl, hJumpCondition field le_rfl, hJumpCondition algebraicIndependentIdentity le_rfl,
    hJumpCondition (P := fun G => LangImpl.PairAlgebraicIndependentCondition_5 G G) lang le_rfl, hJumpCondition hcardToFinset (by norm_num), hJumpCondition root (by norm_num), hJumpCondition minpoly (by norm_num),
    hJumpCondition transfer (by norm_num), hJumpCondition kernel (by norm_num), hJumpCondition relative (by norm_num), hJumpCondition push (by norm_num)⟩

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
