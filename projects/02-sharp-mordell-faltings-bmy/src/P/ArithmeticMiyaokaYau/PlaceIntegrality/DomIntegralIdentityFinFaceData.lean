import P.ArithmeticMiyaokaYau.PlaceIntegrality.SchemeFrame

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData

open PluricanonicalDegree

structure DomIntegralIdentityFinFaceData : Prop where
  aevalEqAlgebraMap : FunctionFieldCurves.CardInjectiveSupportMonomialPrimes
  val : Val.ModelCondition
  valInProof_5 : Val.ValuationValuationSubringCondition_2
  place : NumberFieldPlaceCondition
  valInProof_3 : FormInfFinDimData
  placeInProof_5 : FrameConditionAbsoluteValueCondition
  rat : FrameRationalPointCondition_2
  schemeInProof : Scheme.CMFieldPropertiesCentreSmoothCurve
  change : SmoothCurve.PerfectFieldIsAlgebraicCondition
  schemeInProof_5 : Scheme.NumberFieldSmoothCurveCondition_11
  schemeInProof_10 : Scheme.AlgebraMapRationalPointCondition
  detIdentityLeM : Scheme.GroundNumberFieldCondition
  schemeInProof_8 : Scheme.AlgebraMapCondition_15
  schemeInProof_3 : Scheme.SubmoduleSpanCondition_13
  schemeInProof_4 : Scheme.SubfieldValuationSubringCondition
  schemeInProof_9 : Scheme.NumberFieldSmoothCurveCondition_15
  schemeInProof_6 : Scheme.MvPolynomialFinrankCondition
  towerImpl : Scheme.TowerConstantsImpl
  valuationConditionIff : Scheme.MatrixLinearIndependentCondition
  schemeInProof_11 : Scheme.FinitePlaceValuationSubringCondition
  schemeInProof_7 : Scheme.NumberFieldSmoothCurveCondition_5

theorem valDual (supportedInProof_2 : ValCondition_9) (valCondition_21 : ValCondition_10) (valCondition_22 : ValCondition_23) (valCondition_25 : ValCondition_28)
    (valCondition_24 : ValCondition_18) (placeInProof_32 : ArithmeticCondition_48) (placeInProof_43 : ValuationConditionFilterCondition_2) (valCondition_26 : ValCondition_15)
    (valCondition_23 : ValCondition_4) (placeInProof_42 : ValFrameConditionCondition) (placeInProof_35 : FrameConditionSchemeCondition) (placeInProof_39 : FrameConditionSchemeCondition_3)
    (placeInProof_38 : FrameConditionSchemeCondition_2) (cardFinset_2 : FrameConditionSchemeCondition_5) (placeInProof_37 : FrameConditionSchemeCondition_4) (schemeCondition_7 : SchemeCondition_2)
    (schemeCondition_6 : SchemeCondition_3) (schemeCondition_5 : SchemeCondition) (placeInProof_33 : ArithmeticAbelianHeightsCondition_49) (placeInProof_41 : SchemeTowerConstantsCondition)
    (baseInProof_25 : ValuationConditionBaseBoundCondition) (placeInProof_36 : SchemeSmoothCurveCondition_2) (placeInProof_44 : SchemeSmoothCurveCondition) (arithmeticAbelianHeights_28 : FilterConditionCondition)
    (placeInProof_40 : SmoothCurveFrameConditionCondition) (placeInProof_34 : SchemeBaseCondition) :
    DomIntegralIdentityFinFaceData → NumberFieldSmoothCurveCondition_4 ∧ ((∀ g, 2 ≤ g → SmoothCurve.NumberFieldSmoothCurveCondition g) → NumberFieldFinrankCondition_44 → NumberFieldSmoothCurveCondition_8) := fun g =>
  have hPlace_7 : TendstoFinsetSumCondition := supportedInProof_2 g.aevalEqAlgebraMap g.val
  have hPlace_10 : AbsoluteValueMatrixCondition_7 := valCondition_21
  have hPlace_4 : AbsoluteValueEvalCondition_2 := valCondition_22
  have hPlace_17 : AbsoluteValueIsNonarchimedean_6 := valCondition_25 g.aevalEqAlgebraMap g.val g.valInProof_3.eq hPlace_4
  have hPlace_5 : AbsoluteValueIsNonarchimedean_3 := valCondition_24 g.val g.valInProof_5 hPlace_17
  have hPlace_13 : CardFilterCardCondition := placeInProof_32 g.aevalEqAlgebraMap g.val
  have hTagConditionIdentity : TagCondition_2 := placeInProof_43
  have hPlace_9 : AlgebraMapMinCondition := valCondition_26 g.val hPlace_17 hPlace_13 hTagConditionIdentity
  have hPlace_16 : ENNRealOfRealCondition := valCondition_23
  have hEmbeddingConditionIdentity : EmbeddingCondition := placeInProof_42 g.val hPlace_9 hPlace_16
  have hPlace_11 : TendstoHeightPushCondition := placeInProof_35
  have hPlaceIdentity_6 : InjectiveInfinitePlaceCondition := placeInProof_39 g.place
  have hPlace_14 : LinearIndependentSubalgebraCondition := placeInProof_38 g.aevalEqAlgebraMap g.valInProof_3.eq hPlace_7 hPlace_10
  have hPlaceIdentity_13 : NumberFieldAddSubmonoidCondition := cardFinset_2 g.place hPlace_5 hEmbeddingConditionIdentity hPlace_11 hPlaceIdentity_6 hPlace_14
  have hFrameConditionEqRat : FrameCondition_11 := placeInProof_37 g.aevalEqAlgebraMap g.rat
  have hSchemeIdentity_4 : FieldAlgebraMapCondition := schemeCondition_7 g.schemeInProof
  have hSchemeIdentity : FrameRationalPointCondition := schemeCondition_6 g.aevalEqAlgebraMap g.schemeInProof g.schemeInProof_5 g.schemeInProof_10 hSchemeIdentity_4
  have hPlaceIdentity_9 : NumberFieldFinrankCondition_17 := schemeCondition_5 g.aevalEqAlgebraMap g.place g.valInProof_3 g.placeInProof_5 hPlace_7 hSchemeIdentity
  have hPlace_8 : ArithmeticAbelianHeightsCondition_23 :=
    placeInProof_33 g.aevalEqAlgebraMap g.place g.schemeInProof g.schemeInProof_5 g.detIdentityLeM g.schemeInProof_8 g.schemeInProof_3 g.schemeInProof_4 g.schemeInProof_9 hSchemeIdentity_4
  have hSchemeIdentity_3 : NumberFieldSmoothCurveCondition_31 := placeInProof_41 g.schemeInProof
  have hBaseEqScheme : Base := baseInProof_25 g.schemeInProof g.schemeInProof_5 g.detIdentityLeM g.schemeInProof_3 g.schemeInProof_6 g.towerImpl
  have hSchemeIdentity_7 : FrameFinitePlaceCondition_5 := placeInProof_36 g.aevalEqAlgebraMap g.schemeInProof g.schemeInProof_5 g.valuationConditionIff g.schemeInProof_11
  have hSchemeIdentity_5 : EtaleCoordinatesCoordConstPrimesData := placeInProof_44 g.schemeInProof g.place
  have hPlaceIdentity_12 : DepMatrixCondition := arithmeticAbelianHeights_28 g.change g.place hPlaceIdentity_13 hPlace_8 hSchemeIdentity_5
  have hPlace_6 : NumberFieldSmoothCurveCondition_4 :=
    placeInProof_40 g.aevalEqAlgebraMap g.change g.place hPlaceIdentity_13 hFrameConditionEqRat hPlaceIdentity_9 hPlace_8 hSchemeIdentity_3 hBaseEqScheme hSchemeIdentity_5
  ⟨hPlace_6, placeInProof_34 g.place g.schemeInProof_7 hSchemeIdentity hPlace_8 hBaseEqScheme hSchemeIdentity_7 hSchemeIdentity_5 hPlaceIdentity_12
    hPlace_6⟩

end Arithmetic.Parshin.ConeFintypeDecEqLabelData
