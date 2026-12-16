import P.ArithmeticMiyaokaYau.NodalCharts.MvPolynomialGenusInsert
import P.ArithmeticMiyaokaYau.NodalCharts.PlaceScheme
import P.ArithmeticMiyaokaYau.NodalCharts.PowNeZeroMvPolynomial

namespace Arithmetic.Parshin

open SectionsConesFramesSeparatesData

theorem placeSchemeScheme : NumberFieldAddSubmonoidCondition ∧ MatrixLinearIndependentCondition_2 :=
  placeScheme schemeInProof change ackGt_2 (ToLinearMapSmulEqZModAddRightData.pushNotInProof rootIff_2.2.2.1 rootIff_2.2.2.2.1 rootIff_2.2.2.2.2)

theorem finitePlaceLeInfinitePlace : NumberFieldAddSubmonoidCondition := placeSchemeScheme.1

theorem arithmeticInProof_280 : MatrixLinearIndependentCondition_2 := placeSchemeScheme.2

theorem szpiroConjectureSharpOverField : SzpiroImpl := SlopeInequality.szpiroConjectureSharpOverField finitePlaceLeInfinitePlace lamLamGt

theorem bothValuationIdentity : LogDiscrCondition_2 := SlopeInequality.bothValuationIdentity finitePlaceLeInfinitePlace genusEqLog rootIffScheme

theorem bothMulZero : ArithmeticCondition_310 := SlopeInequality.bothMulZero arithmeticInProof_280 lamLamGt

theorem bothLogGt : LogDiscrCondition_4 := SlopeInequality.bothLogGt arithmeticInProof_280 genusEqLog rootIffScheme

theorem valuationIdentityFieldSimp : NumberFieldSmoothCurveCondition_39 := SlopeInequality.valuationIdentityFieldSimp bothValuationIdentity rootIffScheme SmoothCurve.szpiroCount_7

theorem castPosPosOfNeZero : NumberFieldSmoothCurveCondition_28 := SlopeInequality.castPosPosOfNeZero valuationIdentityFieldSimp

theorem valuationSubringSubtype_2 : SmoothCurveHeightOneSpectrum_5 :=
  SlopeInequality.valuationSubringSubtype_2 PluricanonicalDegree.haveIPrime rootIff_2.1 rootIff_2.2.1 rootIff_2.2.2.1 rootIff_2.2.2.2.1 rootIff_2.2.2.2.2

theorem powNeZeroMvPolynomial : SmoothCurveHeightOneSpectrum_4 :=
  SlopeInequality.powNeZeroMvPolynomial (compactnessRegSpecialise schemeInProof change) evalEqPow.heightInProof rootIff_2.1 rootIff_2.2.1 rootIff_2.2.2.1 rootIff_2.2.2.2.1 rootIff_2.2.2.2.2

end Arithmetic.Parshin
