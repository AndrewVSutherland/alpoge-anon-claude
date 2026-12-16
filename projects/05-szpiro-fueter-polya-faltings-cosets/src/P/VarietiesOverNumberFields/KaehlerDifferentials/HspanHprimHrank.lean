module
public import P.VarietiesOverNumberFields.KaehlerDifferentials.ArithmeticSchemeSetting
public import P.VarietiesOverNumberFields.KaehlerDifferentials.MvPolynomialUniqueAlgEquiv
public import P.VarietiesOverNumberFields.KaehlerDifferentials.HGGMulBound
public import P.VarietiesOverNumberFields.KaehlerDifferentials.Hspan
public import P.VarietiesOverNumberFields.KaehlerDifferentials.HaffineHq
public import P.VarietiesOverNumberFields.KaehlerDifferentials.IsLtSubset
public import P.VarietiesOverNumberFields.KaehlerDifferentials.IsAffineOpenChart
public import P.VarietiesOverNumberFields.KaehlerDifferentials.MatrixDet
public import P.VarietiesOverNumberFields.KaehlerDifferentials.ExteriorPowerAlternatingMapLinear
public import P.VarietiesOverNumberFields.KaehlerDifferentials.HformRangeConst
public import P.VarietiesOverNumberFields.KaehlerDifferentials.ZeroLocusChart
public import P.VarietiesOverNumberFields.KaehlerDifferentials.HprimHrank
public import P.VarietiesOverNumberFields.KaehlerDifferentials.ExistsPrimitiveElementOneNeZero
public import P.VarietiesOverNumberFields.KaehlerDifferentials.ChartFunctionFieldIsFractionRingOf
public import P.VarietiesOverNumberFields.KaehlerDifferentials.SmoothExistsIsStandardSmoothOf
public import P.VarietiesOverNumberFields.KaehlerDifferentials.FiniteOfRankEqNatFinrank
public import P.VarietiesOverNumberFields.KaehlerDifferentials.HcoefMvPolynomial
public import P.VarietiesOverNumberFields.KaehlerDifferentials.HspanIdealIdentity
public import P.VarietiesOverNumberFields.KaehlerDifferentials.JacobsonSpaceIsLocallyClosed
public import P.VarietiesOverNumberFields.KaehlerDifferentials.SmoothOfRelativeDimensionExistsIs
public import P.EffectiveVojtaInequality.ModelProximityRelations.ComputableConst
public import P.VarietiesOverNumberFields.KaehlerDifferentials.HformHcomp
public import P.VarietiesOverNumberFields.KaehlerDifferentials.ExistsNatGtBoundedDegree
public import P.VarietiesOverNumberFields.KaehlerDifferentials.IsLtHx
public import P.VarietiesOverNumberFields.KaehlerDifferentials.HxUHDU
public import P.VarietiesOverNumberFields.KaehlerDifferentials.PresheafStalk
public import P.VarietiesOverNumberFields.KaehlerDifferentials.SmoothOfRelativeDimensionExistsIs2

@[expose] public section

namespace Arithmetic.V.SchemeSetting
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

theorem proConditionJump {G : ℕ → ℕ} (h₀ : ValuationCondition G) (bGt : ChainLiftValidData G SizeCalculus.ModelCondition) :
    (CharZeroIntermediateFieldCondition_4.ProCondition_3 (jump^[3] G) → ArithmeticSchemeSettingCondition_3 (jump (jump^[3] G))) ∧
      (CharZeroIntermediateFieldCondition_4.ProConditionPairConditionCondition (jump^[3] G) → ArithmeticSchemeSettingCondition_19 (jump (jump^[3] G))) := by
  have top := bGt _ (h₀.jumpLeRoot 0 3)
  have three : jump^[0 + 3] G = jump (jump^[2] G) := Function.iterate_succ_apply' jump 2 G
  have both := jumpInProof_25 mvPolynomialUniqueAlgEquiv hGGMulBound (h₀.valuationConditionEffectiveForm 2)
  rw [← three] at both
  exact hformHcomp exteriorPowerAlternatingMapLinear (hformRangeConst zeroLocusChart)
    (isLtHx (haffineHq isLtSubset isAffineOpenChart) jacobsonSpaceIsLocallyClosed
      (hxUHDU (presheafStalk_3 smoothOfRelativeDimensionExistsIs_3
        smoothOfRelativeDimensionExistsIs matrixDet_11)))
    _ _ (liftJump_2 (h₀.valuationConditionEffectiveForm 3)) top both.1 both.2

theorem computableCondition_87 (w : ValuationConditionAckCondition) (e : ValuationConditionJumpAckCondition) (h : CharZeroIntermediateFieldCondition_4.ExplicitInequalitiesImpl) : ComputableCondition_79 := by
  have a := proConditionJump w.1 fun _ h => (w.2.2 _ h).existsLift.1
  have b := proConditionJump e.1 fun _ h => (e.2.2 _ h).weak.existsLift.1
  unfold CharZeroIntermediateFieldCondition_4.ExplicitInequalitiesImpl CharZeroIntermediateFieldCondition_4.effectiveFormJump_4 CharZeroIntermediateFieldCondition_4.effectiveFormJump_5 at h
  unfold ComputableCondition_79 effectiveFormJump_8 effectiveFormJump_7 CharZeroIntermediateFieldCondition_4.effectiveFormJump_4 CharZeroIntermediateFieldCondition_4.effectiveFormJump_5
  exact ⟨⟨computableConst _ h.2.1, b.1 h.2.2.1⟩, computableConst _ h.1.1, a.2 h.1.2.2.1⟩

theorem hspanHprimHrank_2 (h : ComputableCondition_79) : NumberFieldIdealSheafDataCondition_2 :=
  existsNatGtBoundedDegree (hspanInProof (hprimHrank existsPrimitiveElementOneNeZero
    chartFunctionFieldIsFractionRingOf smoothExistsIsStandardSmoothOf_2 finiteOfRankEqNatFinrank zeroLocusChart hcoefMvPolynomial_2
    hspanIdealIdentity) smoothExistsIsStandardSmoothOf_2 isAffineOpenChart jacobsonSpaceIsLocallyClosed
    smoothOfRelativeDimensionExistsIs) _ h.1.2

end Arithmetic.V.SchemeSetting
