import P.ArithmeticMiyaokaYau.NodalCharts.Exact
import P.ArithmeticMiyaokaYau.NodalCharts.SubgroupBGt
import P.ArithmeticMiyaokaYau.NodalCharts.Done
import P.ArithmeticMiyaokaYau.NodalCharts.SmoothCurveHeightOneSpectrum3

namespace Arithmetic.Parshin

open SectionsConesFramesSeparatesData

theorem subgroupBGtScheme : NumberFieldSmoothCurveCondition_30 := (subgroupBGt schemeInProof change ackGt_2 SubElimCondition.arithmeticInProof_134 arithmeticInProof_135).1

theorem lamLamGt : NumberFieldSmoothCurveCondition_14 := (subgroupBGt schemeInProof change ackGt_2 SubElimCondition.arithmeticInProof_134 arithmeticInProof_135).2

theorem genusEqLog : NumberFieldSmoothCurveCondition_19 := FormsNcardCondition.genusEqLog rootIffScheme lamLamGt

theorem genusInsert : NumberFieldSmoothCurveCondition_32 := FormsNcardCondition.genusInsert

theorem arithmeticInProof_322 : GenusConditionDerivationCondition_2 := doneInterDone SubElimCondition.arithmeticInProof_134

theorem doneScheme_4 : SmoothCurveHeightOneSpectrum :=
  ValuationIdentityCondition.done (compactnessRegSpecialise schemeInProof change) evalEqPow.heightInProof rootIff_2.1 rootIff_2.2.1 rootIff_2.2.2.1 rootIff_2.2.2.2.1 rootIff_2.2.2.2.2

theorem mvPolynomialGenusInsert : SmoothCurveHeightOneSpectrum_7 := ValuationIdentityCondition.mvPolynomialInProof_4 genusInsert doneScheme_4

end Arithmetic.Parshin
