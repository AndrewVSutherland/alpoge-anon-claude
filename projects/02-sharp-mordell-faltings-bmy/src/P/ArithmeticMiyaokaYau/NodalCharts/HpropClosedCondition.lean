import P.ArithmeticMiyaokaYau.NodalCharts.SzpiroConjectureSharpOverField3
import P.ArithmeticMiyaokaYau.ResidueFieldModels.Done
import P.ArithmeticMiyaokaYau.NodalCharts.SzpiroConjectureSharpOverField2
import P.ArithmeticMiyaokaYau.ResidueFieldModels.HpropClosedCondition
import P.ArithmeticMiyaokaYau.NodalCharts.RootIff

namespace Arithmetic.Parshin

open SectionsConesFramesSeparatesData

theorem doneScheme_5 : NumberFieldSmoothCurveCondition_13 :=
  DerivationIntermediateFieldCondition.done schemeInProof (compactnessRegSpecialise schemeInProof change).aevalEqAlgebraMap (ToLinearMapSmulEqZModAddRightData.pushNotInProof rootIff_2.2.2.1 rootIff_2.2.2.2.1 rootIff_2.2.2.2.2)

theorem doneScheme_3 : ArithmeticCondition_274 := DerivationIntermediateFieldCondition.finitePlaceLeInfinitePlace doneScheme_5 finitePlaceLeInfinitePlace

theorem szpiroConjectureSharpOverFieldDone : ArithmeticCondition_178 := DerivationIntermediateFieldCondition.szpiroConjectureSharpOverField doneScheme_5 szpiroConjectureSharpOverField

theorem doneScheme_2 : LogDiscrCondition_3 := DerivationIntermediateFieldCondition.maximalIdealIdentity doneScheme_5 bothValuationIdentity

theorem doneScheme : NumberFieldSmoothCurveCondition_33 := DerivationIntermediateFieldCondition.adjoinIntegralClosure doneScheme_5 castPosPosOfNeZero

theorem schemeRootIff : SmoothCurveHeightOneSpectrum_2 :=
  DerivationIntermediateFieldCondition.heightConjectureIffRoot_2 (compactnessRegSpecialise schemeInProof change) evalEqPow.heightInProof rootIff_2.1 rootIff_2.2.1 rootIff_2.2.2.1 rootIff_2.2.2.2.1 rootIff_2.2.2.2.2

theorem rootIff_18 : SmoothCurveHeightOneSpectrum_6 := DerivationIntermediateFieldCondition.rootIff_2 schemeRootIff

theorem hpropClosedCondition : NumberFieldSmoothCurveCondition_34 := DerivationIntermediateFieldCondition.hpropClosedCondition schemeInProof

end Arithmetic.Parshin
