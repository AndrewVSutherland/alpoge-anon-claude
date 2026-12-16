import P.ArithmeticMiyaokaYau.SlopeInequalities.HyperbolicGtAck
import P.ArithmeticMiyaokaYau.NodalCharts.PoleSpanRangeMap
import P.ArithmeticMiyaokaYau.BranchFrames.BranchFinish
import P.ArithmeticMiyaokaYau.SlopeInequalities.HaveIPrimePolynomialIdentityMap
import P.ArithmeticMiyaokaYau.ResidueFieldModels.Scheme
import P.CanonicalClassInequality.WeightedNodeInequality.Done
import P.ArithmeticMiyaokaYau.PlaceIntegrality.NumberFieldSmoothCurveCondition
import P.ArithmeticMiyaokaYau.NodalCharts.GenusEqLog

namespace Arithmetic.Parshin

open PluricanonicalDegree SectionsConesFramesSeparatesData

theorem bGtSpanRange : SpecialisationHeights.ModelCondition :=
  SpecialisationHeights.bGt evalEqPow.spanRange_3 evalEqPow.heightInProof_3 (subgroupInProof_28.bGt evalEqPow) haveIPrime
    (ModuliHeights.HeightDuality.done evalEqPow.spanRange_3 evalEqPow.aevalEqAlgebraMap evalEqPow.heightInProof_3)

theorem bGtSubgroup : UnivFilterCondition.ModelCondition := UnivFilterCondition.bGt evalEqPow.aevalEqAlgebraMap evalEqPow.heightInProof (subgroupInProof_28.bGt evalEqPow)

theorem doneInterDone (s : SubElimCondition.CharZeroIntermediateFieldCondition_10) : GenusConditionDerivationCondition_2 :=
  CanonicalClassInequality.SubringOrderExponentTestData.done evalEqPow (NodalReduction.done evalEqPow) s interDone.1 interDone.2.1 interDone.2.2

theorem subgroupBGt_3 (f : GenusConditionDerivationCondition_2) (d : IntermediateFieldAdjoinCondition_3) : NumberFieldFinrankCondition_100 :=
  have v := subgroupInProof_28.bGt evalEqPow
  haveIPrimePolynomialIdentityMap evalEqPow.aevalEqAlgebraMap v d (DataImpl.SubringOrderExponentTestData.done evalEqPow (FunctionFieldCurves.VariantsImpl.done FunctionFieldCurves.detGtFromBlocks).2.2.1 v haveIPrime bGtSpanRange
    bGtSubgroup (Loc.poleSpanRangeMap (Loc.hGGIndepHspanHsize evalEqPow (NodalReduction.done evalEqPow) v)) f)

open DataImpl in
theorem multiplicityLeMul : DataImpl.FrameCondition_5 :=
  have v := subgroupInProof_28.bGt evalEqPow
  have re := hcardHunit evalEqPow.aevalEqAlgebraMap v.cardIffValuationIdentity
  have evalIdentity_4 := idealBoundTwo evalEqPow.aevalEqAlgebraMap v.valuationInProof_4 re (powBoundEvalDistinct evalEqPow.aevalEqAlgebraMap v re)
    (twoFin evalEqPow.aevalEqAlgebraMap v v.valuationInProof_7 (evalIdentityValuation v.poly) re)
  have en := finParam evalEqPow.aevalEqAlgebraMap v.cardIffValuationIdentity
  have injectiveIdentity := disjointUnionUnion v.valuationInProof_4 haveIPrime
  have inrLeValuation := powNonnegIInfNonneg evalEqPow.aevalEqAlgebraMap v.cardIffValuationIdentity bGtSpanRange.mvPolynomialIffEval
  evalIdentityInjectiveIdentity haveIPrime bGtSpanRange.mvPolynomialIffEval evalIdentity_4 en injectiveIdentity (injectiveIdentityLog haveIPrime injectiveIdentity) inrLeValuation
    (arithmeticInProof_12 bGtSpanRange bGtSubgroup en (algMon bGtSpanRange (algMon_2 bGtSpanRange)) inrLeValuation)

open ConeFintypeDecEqLabelData in
theorem mvPolynomialGamMax (g : ConeFintypeDecEqLabelData.DomIntegralIdentityFinFaceData) (p : ∀ g, 2 ≤ g → SmoothCurve.NumberFieldSmoothCurveCondition g) (b : NumberFieldFinrankCondition_100) : ConeFintypeDecEqLabelData.NumberFieldSmoothCurveCondition_29 :=
  have tr := mvPolynomialInProof_168 g.aevalEqAlgebraMap g.val g.valInProof_3.eq valCondition
  have lo := gamMax g.place (applyNatCastLeOne g.val g.valInProof_5 tr)
    (swapExfalso g.val (hbasisInr_2 g.val tr (finiteDimensionalIntermediateField_3 g.aevalEqAlgebraMap g.val) existsNeOfOneLtCardCardFin) valCondition_5) intermediateFieldIntermediateField (partInr g.place)
    (hpreimageSubPlace g.aevalEqAlgebraMap g.valInProof_3.eq (valCondition_4 g.aevalEqAlgebraMap g.val) valCondition_3)
  have toSubmoduleInProof_2 := schemeCondition_2 g.schemeInProof
  have tendstoGtCoeff := letIField g.aevalEqAlgebraMap g.place g.schemeInProof g.schemeInProof_5 g.detIdentityLeM g.schemeInProof_8 g.schemeInProof_3 g.schemeInProof_4 g.schemeInProof_9 toSubmoduleInProof_2
  have ex := hcompOfAlgebraMapEq g.schemeInProof g.place
  relBound_29 g.place g.schemeInProof_7 (schemeCondition_3 g.aevalEqAlgebraMap g.schemeInProof g.schemeInProof_5 g.schemeInProof_10 toSubmoduleInProof_2) tendstoGtCoeff
    (schemeTower g.schemeInProof g.schemeInProof_5 g.detIdentityLeM g.schemeInProof_3 g.schemeInProof_6 g.towerImpl) (Scheme.schemeInProof_14 g.schemeInProof g.aevalEqAlgebraMap) ex
    (onePosHspan g.change g.place lo tendstoGtCoeff ex) multiplicityLeMul p b

theorem subgroupBGt (k : Scheme.CMFieldPropertiesCentreSmoothCurve) (w : SmoothCurve.PerfectFieldIsAlgebraicCondition) (p : ∀ g, 2 ≤ g → SmoothCurve.NumberFieldSmoothCurveCondition g)
    (s : SubElimCondition.CharZeroIntermediateFieldCondition_10) (d : IntermediateFieldAdjoinCondition_3) : NumberFieldSmoothCurveCondition_30 ∧ NumberFieldSmoothCurveCondition_14 :=
  have m := mvPolynomialGamMax (compactnessRegSpecialise k w) p (subgroupBGt_3 (doneInterDone s) d)
  ⟨ConeFintypeDecEqLabelData.subgroupBGtScheme m, ConeFintypeDecEqLabelData.lamLamGt m (pairIdentityIsAlgebraicZero k w)⟩

end Arithmetic.Parshin
