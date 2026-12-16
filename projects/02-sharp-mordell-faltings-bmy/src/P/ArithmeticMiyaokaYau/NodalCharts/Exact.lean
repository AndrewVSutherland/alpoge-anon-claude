import P.ArithmeticMiyaokaYau.NodalCharts.ReverseSquarefree
import P.ArithmeticMiyaokaYau.NodalCharts.Exact2
import P.ArithmeticMiyaokaYau.SlopeInequalities.Change
import P.ArithmeticMiyaokaYau.SlopeInequalities.HyperbolicGtAck

namespace Arithmetic.Parshin

open SectionsConesFramesSeparatesData

theorem schemeInProof_16 : NumberFieldSmoothCurveCondition_6 := (hyperbolicGtAck schemeInProof change ackGt_2 SubElimCondition.arithmeticInProof_134 arithmeticInProof_135).1

theorem mvPolynomialInProof_376 : NumberFieldSmoothCurveCondition_8 := (hyperbolicGtAck schemeInProof change ackGt_2 SubElimCondition.arithmeticInProof_134 arithmeticInProof_135).2

theorem schemeInProof_19 : NumberFieldSmoothCurveCondition_4 := pairIdentityIsAlgebraicZero schemeInProof change

theorem doneRootIff : SmoothCurveValuationSubringCondition := ToLinearMapSmulEqZModAddRightData.done rootIff_2.1 rootIff_2.2.1 rootIff_2.2.2.1 rootIff_2.2.2.2.1 rootIff_2.2.2.2.2

theorem notInPrimeDone : SmoothCurveHeightOneSpectrum_3 :=
  notInPrime.done (compactnessRegSpecialise schemeInProof change) evalEqPow.heightInProof rootIff_2.1 rootIff_2.2.1 rootIff_2.2.2.1 rootIff_2.2.2.2.1 rootIff_2.2.2.2.2

theorem schemeInProof_7 : Scheme.NumberFieldSmoothCurveCondition_5 := (Scheme.evalEqUniv_2 schemeInProof evalEqPow.aevalEqAlgebraMap).schemeInProof_7

theorem rootIffScheme : NumberFieldSmoothCurveCondition_3 := FormsNcardCondition.rootIffScheme rootIff_2.1 Scheme.closedCondition schemeInProof_7

theorem exact : ValuationSubringMvPolynomial := FormsNcardCondition.exact rootIffScheme mvPolynomialInProof_376

theorem smoothHypersurfacesExplicitBounds : MvPolynomialIsHomogeneousCondition_6 := matrixRadicalArrGt SubElimCondition.arithmeticInProof_134

end Arithmetic.Parshin
