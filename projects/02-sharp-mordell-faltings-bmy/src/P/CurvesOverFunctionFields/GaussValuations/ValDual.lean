import P.CurvesOverFunctionFields.LocalNodalReduction.OrderOneCentersIsolated

namespace Arithmetic.Parshin.Val

open FunctionFieldCurves

theorem valDual (h1 : ValuationConditionProCondition) (h2 : ValuationConditionCondition_5) (h3 : ValuationConditionProCondition_2) (h4 : ArithmeticValCondition_4) (h5 : ArithmeticConditionCondition_21) (h6Impl : ArithmeticConditionCondition_65)
    (h7 : ArithmeticConditionCondition_44) (h8Impl : CardConditionSchemeSettingCondition) (h9Impl : ArithmeticConditionCondition_37) (h10Impl : ArithmeticConditionCondition_32) (h11Impl : ValuationConditionCondition_22)
    (h12 : ArithmeticCondition_121) (h13 : ValuationConditionBelowCondition) (depCondition_6 : ValuationConditionBelowCondition_2) (depInProof_131 : CardConditionCondition_2) (expInProof_148 : ValuationConditionBelowCondition_4)
    (depInProof_132 : ValuationConditionBelowCondition_3) (memComplSingletonIff_4 : ValuationConditionOrderOneCenters_2) (memComplSingletonIff_6 : ValuationConditionOrderOneCenters) (memComplSingletonIff : ValuationConditionOrderOneCenters_3) (h21 : OrderOneCentersIsolatedCondition)
    (memComplSingletonIff_2 : OrderOneCentersIsolatedValuation) (h23 : NumberFieldMvPolynomialCondition_11) (zModCastHom_3 : ValuationConditionCondition_12) (memComplSingletonIff_5 : ValuationConditionCondition_36) (memComplSingletonIff_7 : ArithmeticValCondition_2) (memComplSingletonIff_3 : ArithmeticValCondition)
    (pointsInProof_14 : ArithmeticValCondition_5) (pointsInProof_17 : ArithmeticValCondition_3) (hPowBound_74 : ArithmeticValCondition_6) (h31 : ArithmeticValCondition_7) :
    CardInjectiveSupportMonomialPrimes → FrameDerivationCondition → NodalReduction.IsAlgebraicValuationCondition_2 → NodalReduction.FramePlaceCondition → ModelCondition := fun c p e d =>
  have valuationInProof_4 : AbsoluteValueValuationCondition := h1
  have valuationCondition_5 : ValuationCondition_7 := h2
  have hValuationConditionIdentity_10 : ValuationTranscendentalCondition := h3 e valuationCondition_5
  have valuationInProof_39 : FiniteDimensionalCharZeroCondition_3 := h4 e
  have polynomialIdentity_7 : FiniteDimensionalCharZeroCondition := h5
  have orderOfCard : FiniteDimensionalCharZeroCondition_2 := h6Impl polynomialIdentity_7
  have rangeNatDegree_6 : FramePlaceCondition_10 := h7 c
  have cardIffValuationIdentity : FiniteDimensionalSubalgebraCondition := h8Impl c d
  have valuationInProof_7 : FrameConditionPlaceCondition_2 := h9Impl c cardIffValuationIdentity rangeNatDegree_6
  have mvPolynomialInProof_55 : FrameConditionNatDegreeCondition := h10Impl c cardIffValuationIdentity rangeNatDegree_6
  have valuationInProof_15 : FrameConditionSubmoduleCondition := h11Impl c cardIffValuationIdentity
  have traceForm : PrimeCharPCondition_10 := h12 c cardIffValuationIdentity rangeNatDegree_6 valuationInProof_7 valuationInProof_15
  have hParent_2 : FrameConditionDerivationCondition := h13 c cardIffValuationIdentity
  have valuationInProof_13 : FrameDerivationCondition_3 := depCondition_6 c p cardIffValuationIdentity traceForm hParent_2
  have evalDistinct_2 : ConstantHAbcStatementCondition := depInProof_131 cardIffValuationIdentity mvPolynomialInProof_55
  have valuationInProof_12 : FrameConditionValuationCondition_9 := expInProof_148 valuationCondition_5 hValuationConditionIdentity_10 valuationInProof_39 cardIffValuationIdentity mvPolynomialInProof_55
  have below : BelowInProof := depInProof_132 valuationCondition_5 orderOfCard cardIffValuationIdentity mvPolynomialInProof_55
  have valInProof_5 : ValuationValuationSubringCondition_2 := memComplSingletonIff_4 valuationCondition_5
  have valuationInProof_16 : FrameConditionValuationCondition_4 := memComplSingletonIff_6 valuationCondition_5 orderOfCard cardIffValuationIdentity mvPolynomialInProof_55 valInProof_5
  have updateMembership_2 : IsAlgClosedCharZeroCondition_13 := memComplSingletonIff valuationCondition_5
  have framesInProof_3 : OrderOneCentersIsolated := h21 valuationCondition_5
  have powEqOne_4 : IsAlgClosedCharZeroCondition_22 := memComplSingletonIff_2 updateMembership_2 framesInProof_3
  have powDvdIdeal : lamInProof := h23 c e valuationCondition_5 cardIffValuationIdentity powEqOne_4
  have hValuationConditionIdentity_8 : ValuationMaxCondition := zModCastHom_3 valuationCondition_5
  have hTraceFormIdentity : FrameConditionValuationCondition_3 := memComplSingletonIff_5 valuationCondition_5 cardIffValuationIdentity valuationInProof_15 traceForm hValuationConditionIdentity_8
  have parent : ValuationInjectiveCondition := memComplSingletonIff_7
  have edge : MvPolynomialWittVectorDegJacData := memComplSingletonIff_3 parent
  have onePointZMod_25 : FrameConditionValuationCondition_5 := pointsInProof_14 valuationInProof_15 traceForm evalDistinct_2 hTraceFormIdentity parent
  have valuationInProof_18 : FrameConditionValuationCondition_7 := pointsInProof_17 valuationInProof_15 traceForm hTraceFormIdentity edge
  have hParent : MatrixMvPolynomialCondition_23 := hPowBound_74
  have valuationInProof_32 : ValuationMvPolynomialCondition_5 := h31 hParent
  ⟨valuationInProof_4, valuationCondition_5, hValuationConditionIdentity_10, polynomialIdentity_7, valuationInProof_39, orderOfCard, rangeNatDegree_6, valuationInProof_7, cardIffValuationIdentity, mvPolynomialInProof_55, valuationInProof_15, traceForm, valuationInProof_13,
    evalDistinct_2, valuationInProof_12, below, valuationInProof_16, powDvdIdeal, onePointZMod_25, valuationInProof_18, hParent, valuationInProof_32⟩

end Arithmetic.Parshin.Val
