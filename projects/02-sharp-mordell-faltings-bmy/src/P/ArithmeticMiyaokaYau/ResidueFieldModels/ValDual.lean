import P.ArithmeticMiyaokaYau.ResidueFieldModels.TowerConstants

namespace Arithmetic.Parshin.Scheme

theorem valDual (closedCondition_24 : ClosedCondition_7) (closedCondition_28 : ClosedCondition_15) (closedCondition_23 : ClosedCondition_10)
    (closedCondition_20 : ClosedCondition_8) (schemeInProof_29 : ArithmeticVariantsCondition_8) (arithmeticCondition_170 : ArithmeticCondition_38) (closedCondition_26 : ClosedCondition_9)
    (closedCondition_22 : ClosedCondition_12) (hMulDistinct_3 : ClosedCondition_4) (schemeInProof_23 : TowerConstantsCondition) (schemeInProof_31 : GenDataGermConditionCondition_2)
    (schemeInProof_25 : GenDataGermConditionCondition) (germCondition_6 : GermCondition) (schemeInProof_27 : ClosedConditionCondition_4) (closedCondition_21 : ClosedCondition_6)
    (closedCondition_19 : ClosedCondition_13) (closedCondition_29 : ClosedCondition_16) (closedCondition_25 : ClosedCondition_14) (closedCondition_27 : ClosedCondition_5)
    (closedCondition_30 : ClosedCondition_11) (schemeInProof_28 : ClosedTowerConstantsCondition) (schemeInProof_30 : TowerConstantsCondition_6) (schemeInProof_26 : TowerConstantsCondition_5)
    (schemeInProof_32 : TowerConstantsCondition_7) (schemeInProof_33 : TowerConstantsCondition_3) (comonInProof_2 : TowerConstantsFinrankCondition) (schemeInProof_22 : ArithmeticAllDegreesFormCondition_14) :
    CMFieldPropertiesCentreSmoothCurve → FunctionFieldCurves.CardInjectiveSupportMonomialPrimes → (∀ g, 2 ≤ g → SmoothCurve.NumberFieldSmoothCurveCondition g) → NumberFieldWeierstrassCurveCondition_5 → NumberFieldSmoothCurveCondition_6 := fun k c sp fb =>
  have hClosedConditionIdentity : UnitIsUnitPosEuclideanDomainData := closedCondition_24
  have hClosedConditionIdentity_7 : DerivationFiniteTypeCondition := closedCondition_28 k
  have hClosedConditionIdentity_4 : IsDomainDerivationCondition := closedCondition_23 k
  have hClosedConditionIdentity_2 : PerfectFieldENatCondition := closedCondition_20
  have hHdiscConstIdentity : AlgebraicNumbersGenusCondition := schemeInProof_29 k hClosedConditionIdentity
  have hScheme : ModelSubmoduleCondition := arithmeticCondition_170 hClosedConditionIdentity hHdiscConstIdentity
  have hClosedConditionIdentity_11 : SubgroupSubalgebraCondition := closedCondition_26
  have hClosedConditionIdentity_3 : ProjectivizationInfiniteCondition := closedCondition_22
  have hClosedIdentity_5 : ClosedImpl := hMulDistinct_3 hClosedConditionIdentity hClosedConditionIdentity_3
  have hRootArithmeticIdentity : ModelValuationSubringFieldAdjoinData := schemeInProof_23
  have hScheme_4 : SmoothCurveValuationSubringCondition_2 := schemeInProof_31 k
  have hGenDataIdentity : GenData := schemeInProof_25 k hClosedConditionIdentity hClosedConditionIdentity_7 hClosedConditionIdentity_4 hRootArithmeticIdentity hScheme_4
  have hScheme_5 : MatrixLinearIndependentCondition := germCondition_6 k hClosedConditionIdentity hClosedConditionIdentity_2 hGenDataIdentity
  have hScheme_6 : NumberFieldSmoothCurveCondition_5 := schemeInProof_27 k hClosedConditionIdentity
  have hScheme_9 : NumberFieldSmoothCurveCondition_11 := closedCondition_21 k
  have hClosedConditionIdentity_5 : GroundNumberFieldCondition := closedCondition_19 k
  have hClosedConditionIdentity_9 : AlgebraMapCondition_15 := closedCondition_29 c k
  have hClosedConditionIdentity_10 : SubmoduleSpanCondition_13 := closedCondition_25 c hClosedConditionIdentity_5 hClosedConditionIdentity_9
  have hClosedConditionIdentity_6 : SubfieldValuationSubringCondition := closedCondition_27
  have hClosedConditionIdentity_8 : ValuationSubringAbsoluteValue := closedCondition_30 hClosedConditionIdentity hClosedConditionIdentity_3 hClosedConditionIdentity_5 hClosedConditionIdentity_6
  have hGamSubmoduleIdentity : FinitePlaceValuationSubringCondition := schemeInProof_28 hClosedConditionIdentity hScheme hClosedConditionIdentity_11 hClosedIdentity_5 hClosedConditionIdentity_10 hClosedConditionIdentity_8
  have hScheme_2 : PolynomialAlgebraMapCondition_3 := schemeInProof_30 k
  have hScheme_8 : AlgebraMapRationalPointCondition := schemeInProof_26 c k hScheme_2
  have hScheme_7 : MvPolynomialFinrankCondition := schemeInProof_32 hClosedConditionIdentity_5
  have hScheme_3 : NumberFieldSmoothCurveCondition_15 := schemeInProof_33 k
  have hTowerConstantsIdentity_2 : TowerConstantsImpl := comonInProof_2 c k
  schemeInProof_22 k hScheme_5 hScheme_6 hScheme_9 hClosedConditionIdentity_5 hClosedConditionIdentity_10 hGamSubmoduleIdentity hScheme_8 hScheme_7 hScheme_3 hTowerConstantsIdentity_2 sp fb

end Arithmetic.Parshin.Scheme
