import P.FaltingsHeightBounds.ThetaAffineCharts.ValuePosHquotCIdentity
import P.FaltingsHeightBounds.ThetaAffineCharts.MaxNeZero
import P.FaltingsHeightBounds.ThetaAffineCharts.OnePosTrdeg
import P.FaltingsHeightBounds.ThetaAffineCharts.MulPosDvdTrans2
import P.FaltingsHeightBounds.ThetaAffineCharts.AnalyticAtMemUniv
import P.FaltingsHeightBounds.ThetaAffineCharts.ChartDomainTendsto
import P.FaltingsHeightBounds.ThetaAffineCharts.MulPosDvd
import P.FaltingsHeightBounds.ThetaAffineCharts.MulPosDvdMulRight2
import P.FaltingsHeightBounds.ThetaAffineCharts.MulPosDvdMulRight3
import P.FaltingsHeightBounds.ThetaAffineCharts.UnfoldTopFormModel

namespace Arithmetic.AbelianHeights

theorem valuePos_119 : MatrixSiegelCondition_30 :=
  valuePos_117 maxNeZero onePosTrdeg
    mulPosDvdTrans_5 analyticAtMemUniv chartDomainTendsto
    mulPosDvd_3

theorem hquotCIdentity_7 : MatrixSiegelCondition_40 ∧ MatrixSiegelCondition_35 :=
  hcoordHcoeff_5 mulPosDvdMulRight_5 mulPosDvdMulRight_4
    hquotCIdentity_6 valuePosLt_3

theorem hquotCIdentity_11 : MatrixSiegelCondition_40 := hquotCIdentity_7.1

theorem valuePosHquotCIdentity_4 : MatrixSiegelCondition_57 :=
  valuePos_105 valuePos_119 hquotCIdentity_7.2

theorem arithmeticAbelianHeights_294 : NumberFieldTopFormModelCondition_7 := unfoldTopFormModel_2 algebraMapSmul

theorem hquotCIdentity_5 : MatrixSiegelCondition_38 :=
  dvdDvd_2 valuePosLt_2.2 valuePosLt_2.1 arithmeticAbelianHeights_125
    twoPosUnfoldNe valuePosHquotCIdentity_4 hquotCIdentity_11

theorem hquotCIdentity_2 : IntermediateFieldAlgebraicClosure_7 :=
  dimPositiviDvdDvd valuePosLt_2.2 valuePosLt_2.1 arithmeticAbelianHeights_125
    twoPosUnfoldNe valuePosHquotCIdentity_4 hquotCIdentity_11 arithmeticAbelianHeights_294
    factorialKer_2 isPrimeInProof_7 arithmeticAbelianHeights_144

theorem hquotCIdentity_4 : IntermediateFieldAlgebraicClosure_6 :=
  hmDimHmHcoord valuePosLt_2.2 valuePosLt_2.1 arithmeticAbelianHeights_125
    twoPosUnfoldNe valuePosHquotCIdentity_4 hquotCIdentity_11 arithmeticAbelianHeights_294
    factorialKer_2 isPrimeInProof_7 arithmeticAbelianHeights_144

end Arithmetic.AbelianHeights
