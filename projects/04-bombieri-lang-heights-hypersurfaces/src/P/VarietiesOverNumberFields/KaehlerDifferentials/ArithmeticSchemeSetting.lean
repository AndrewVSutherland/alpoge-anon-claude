module
public import P.VarietiesOverNumberFields.KaehlerDifferentials.ComputableCondition2
public import P.BombieriLangHeights.ExplicitHeights.ComputableCondition
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.GateEtale
public import P.EffectiveLogDerivatives.AckermannBounds.ValuationConditionJumpAckCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SchemeSetting
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives SchemeToBaseSpecToBaseData

theorem liftJump_2 {G : ℕ → ℕ} (hG : ValuationCondition G) : Lift G (jump G) :=
  ⟨hG, fun b => by simpa using hG.powLeJump (i := 1) (by norm_num) b⟩

theorem jumpInProof_25 (generator : LiftCondition_164)
    (comparison : LiftCondition_161) {G : ℕ → ℕ} (hG : ValuationCondition G) :
    NumberFieldIntermediateField_3 (jump G) ∧ NumberFieldIdealSheafDataCondition_6 (jump G) := by
  have gb := hG.liftInProof_3 0 fun _ h => generator _ _ h
  have padicIntDistinct := hG.liftInProof_3 1 fun _ h => comparison _ _ h (gb.at hG 1)
  have top : ∀ b, (jump G)^[99 ^ 0] b ≤ jump G b := fun b => by
    rw [pow_zero, Function.iterate_one]
  exact ⟨(gb.next hG) _ top, (padicIntDistinct.next hG) _ top⟩

theorem jumpGenerator (generator : LiftCondition_164) (comparison : LiftCondition_161)
    (tagInProof_2 : LiftCondition_213) (bound : LiftCondition_211) (valuationConditionIff : NumberFieldIdealSheafDataCondition_16)
    (wedge : KaehlerDifferentialAlgebraMap) (formsImpl : NumberFieldCharZeroCondition) (points : NumberFieldSubalgebraCondition_14)
    (value : NumberFieldIdealSheafDataCondition_4) (computableConst : ComputableJumpCondition) (goodHGArithmeticVariants : ValuationConditionAckCondition)
    (hconstJumpBaseHG : ValuationConditionJumpAckCondition) (weak : ExplicitHeights.ArithmeticCondition_14) (elimInProof_3 : ExplicitHeights.CosSinDistCondition) :
    ComputableCondition_95 := by
  obtain ⟨subInProof_6, -, mapDomainEqDegree⟩ := goodHGArithmeticVariants
  obtain ⟨valuationLtIsAlgebraic, -, existsSubalgebraIsAlgebraic⟩ := hconstJumpBaseHG
  have hw := subInProof_6.jumpImpl
  have hs := valuationLtIsAlgebraic.jumpImpl
  obtain ⟨hJumpGenerator_2, hJumpGenerator_4⟩ := jumpInProof_25 generator comparison subInProof_6
  obtain ⟨hJumpGenerator_3, hJumpGenerator⟩ := jumpInProof_25 generator comparison valuationLtIsAlgebraic
  have lw : SizeCalculus.ModelCondition ExplicitHeights.jumpVojtaConst := (mapDomainEqDegree _ fun b => by
    simpa [ExplicitHeights.jumpVojtaConst] using subInProof_6.powLeJump (i := 0) (by norm_num) b).existsLift.1
  have leCiSupBddAboveRangeLe : SizeCalculus.ModelCondition ExplicitHeights.effectiveFormJump_3 := (existsSubalgebraIsAlgebraic _ fun b => by
    simpa [ExplicitHeights.effectiveFormJump_3] using valuationLtIsAlgebraic.powLeJump (i := 0) (by norm_num) b).weak.existsLift.1
  have f := tagInProof_2 valuationConditionIff wedge
  exact ⟨⟨computableConst _ elimInProof_3.1,
      (bound formsImpl points value f _ _ (liftJump_2 hs) leCiSupBddAboveRangeLe hJumpGenerator_3 hJumpGenerator).1 elimInProof_3.2.1⟩,
    computableConst _ weak.1,
    (bound formsImpl points value f _ _ (liftJump_2 hw) lw hJumpGenerator_2 hJumpGenerator_4).2 weak.2.1⟩

theorem jumpExistsLift (model : LiftCondition_215)
    (trdeg : NumberFieldCharZeroCondition_4) (expansionInProof : CharZeroHasTrdegCondition_2)
    (evaluation : NumberFieldCharZeroCondition_2) (aevalInProof_2 : PairMatrixCondition) (computableConst : ComputableJumpCondition)
    (goodHGArithmeticVariants : ValuationConditionAckCondition) (weak : ExplicitHeights.ArithmeticCondition_14) : ComputableCondition_101 := by
  obtain ⟨subInProof_6, -, mapDomainEqDegree⟩ := goodHGArithmeticVariants
  have hw := subInProof_6.jumpImpl
  have existsLift := (mapDomainEqDegree _ fun b => by simpa using subInProof_6.powLeJump (i := 0) (by norm_num) b).existsLift
  exact ⟨computableConst _ weak.1, model trdeg expansionInProof evaluation aevalInProof_2 _ _ (liftJump_2 hw)
    existsLift.1 existsLift.2.2.2.2.2.2.2.1 existsLift.2.2.1 weak.2.2.2.1⟩

theorem sizedRank (sized : ArithmeticSchemeSettingCondition_7) (mvPolynomialLeCard : NumberFieldIdealSheafDataCondition_12)
    (rank : RankDimCondition_2) (comparisonInProof : PrimeSpectrumAdjoinCondition) (dense : OpensIsClosedCondition)
    (parameters : NumberFieldIsClosedCondition_2) (pairCondition_2 : ArithmeticSchemeSettingCondition_22)
    (h : ComputableCondition_95) : NumberFieldIdealSheafDataCondition_2 :=
  pairCondition_2 (sized mvPolynomialLeCard rank comparisonInProof dense parameters) _ h.1.2

theorem arithmeticSchemeSetting_19 (pairCondition_2 : ArithmeticSchemeSettingCondition_18)
    (h : ComputableCondition_101) : NumberFieldModelCondition_5 :=
  pairCondition_2 _ h.2

end Arithmetic.V.SchemeSetting
