module
public import P.SzpiroConjecture.LSeriesBounds.QualitativeNaturalAbcCondition

@[expose] public section

namespace Corollaries

open AbcStatement

theorem corollariesInProof_390 (hconvInProof : HasSumPeriodicCondition) (argumentInProof_9 : CuspFormENNRealCondition) (corollariesInProof_535 : MeasurableSetOfComplexCondition)
    (argumentInProof_24 : CuspFormCondition_2) (liftCondition_217 : LiftCondition_42) : InjectiveDistConditionCondition :=
  liftCondition_217 hconvInProof argumentInProof_9 corollariesInProof_535 argumentInProof_24

theorem corollariesInProof_207 (argumentInProof_43 : CuspFormMellinConvergentCondition) (hconvInProof : HasSumPeriodicCondition)
    (argumentInProof_9 : CuspFormENNRealCondition) (corollariesInProof_535 : MeasurableSetOfComplexCondition) (argumentInProof_24 : CuspFormCondition_2) (liftCondition_217 : LiftCondition_42)
    (hInv : GammaExpCondition_2) (finrankInProof_27 : CorollariesCondition_250) : CuspFormExpCondition_2 :=
  finrankInProof_27 argumentInProof_43 (corollariesInProof_390 hconvInProof argumentInProof_9 corollariesInProof_535 argumentInProof_24 liftCondition_217) hInv

theorem corollariesInProof_503 (argumentInProof_43 : CuspFormMellinConvergentCondition) (hDiv : DivisorsCardCondition_2)
    (hCompInProof_12 : CorollariesCondition_174) : CuspFormCondition_5 :=
  hCompInProof_12 argumentInProof_43 hDiv

theorem corollariesInProof_244 (argumentInProof_43 : CuspFormMellinConvergentCondition) (hconvInProof : HasSumPeriodicCondition) (argumentInProof_9 : CuspFormENNRealCondition)
    (corollariesInProof_535 : MeasurableSetOfComplexCondition) (argumentInProof_24 : CuspFormCondition_2) (liftCondition_217 : LiftCondition_42) (hInv : GammaExpCondition_2)
    (finrankInProof_27 : CorollariesCondition_250) (argumentInProof_111 : DifferentiableExpCondition_7) (hDiv : DivisorsCardCondition_2)
    (hCompInProof_12 : CorollariesCondition_174) (argumentInProof_39 : CorollariesCondition_199) : CuspFormIteratedDerivCondition_2 :=
  argumentInProof_39 (corollariesInProof_207 argumentInProof_43 hconvInProof argumentInProof_9 corollariesInProof_535 argumentInProof_24 liftCondition_217 hInv finrankInProof_27) argumentInProof_111
    (corollariesInProof_503 argumentInProof_43 hDiv hCompInProof_12)

theorem corollariesInProof_308 (argumentInProof_43 : CuspFormMellinConvergentCondition) (argumentInProof_52 : CuspFormAnalyticOnNhdCondition)
    (hdescInProof_3 : CorollariesCondition_265) : WeierstrassCurveCuspFormCondition_2 :=
  hdescInProof_3 argumentInProof_43 argumentInProof_52

theorem corollariesInProof_187 (hMin : WeierstrassCurveIsGloballyMinimal_2) (subfieldInProof_129 : TendstoNaiveHeightCondition) (hCompInProof_8 : CorollariesCondition_121) :
    WeierstrassCurveIsGloballyMinimal_11 :=
  hCompInProof_8 hMin subfieldInProof_129

theorem corollariesInProof_224 (hMin : WeierstrassCurveIsGloballyMinimal_2) (subfieldInProof_129 : TendstoNaiveHeightCondition)
    (hCompInProof_8 : CorollariesCondition_121) (argumentInProof_97 : CorollariesCondition_25) (argumentInProof_11 : PrimeConditionIsOfFinAddOrder)
    (argumentInProof_32 : MatrixIsSymmCondition_4) (updateInProof_19 : CorollariesCondition_168) : WeierstrassCurveIsGloballyMinimal_9 :=
  updateInProof_19 (corollariesInProof_187 hMin subfieldInProof_129 hCompInProof_8) argumentInProof_97 argumentInProof_11 argumentInProof_32

theorem corollariesInProof_483 (hCoeffInProof_10 : WeierstrassCurveIsGloballyMinimal) (xRepInProof_4 : WeierstrassCurveCondition)
    (hCoeffInProof_11 : WeierstrassCurvePrimeCondition) (hCoeffInProof_14 : WeierstrassCurveCuspFormCondition) (hCoeffInProof_13 : WeierstrassCurvePeriodPairCondition_5) (argumentInProof_43 : CuspFormMellinConvergentCondition)
    (argumentInProof_52 : CuspFormAnalyticOnNhdCondition) (argumentInProof_128 : CorollariesCondition_265) (ihxInProof : PrimeLogCondition)
    (hconvInProof : HasSumPeriodicCondition) (argumentInProof_9 : CuspFormENNRealCondition) (corollariesInProof_535 : MeasurableSetOfComplexCondition) (argumentInProof_24 : CuspFormCondition_2)
    (liftCondition_217 : LiftCondition_42) (hInv : GammaExpCondition_2) (finrankInProof_27 : CorollariesCondition_250)
    (argumentInProof_111 : DifferentiableExpCondition_7) (hDiv : DivisorsCardCondition_2) (hCompInProof_12 : CorollariesCondition_174)
    (argumentInProof_39 : CorollariesCondition_199) (argumentInProof_112 : WeierstrassCurveIsGloballyMinimal_8) (hquotInProof_2 : CorollariesCondition_172) :
    WeierstrassCurvePeriodPairCondition_21 :=
  hquotInProof_2 hCoeffInProof_10 xRepInProof_4 hCoeffInProof_11 hCoeffInProof_14 hCoeffInProof_13 (corollariesInProof_308 argumentInProof_43 argumentInProof_52 argumentInProof_128) ihxInProof
    (corollariesInProof_244 argumentInProof_43 hconvInProof argumentInProof_9 corollariesInProof_535 argumentInProof_24 liftCondition_217 hInv finrankInProof_27 argumentInProof_111 hDiv hCompInProof_12 argumentInProof_39) argumentInProof_112

theorem corollariesInProof_379 (hCoeffInProof_10 : WeierstrassCurveIsGloballyMinimal) (xRepInProof_4 : WeierstrassCurveCondition)
    (hCoeffInProof_14 : WeierstrassCurveCuspFormCondition) (argumentInProof_43 : CuspFormMellinConvergentCondition) (hconvInProof : HasSumPeriodicCondition) (argumentInProof_9 : CuspFormENNRealCondition)
    (corollariesInProof_535 : MeasurableSetOfComplexCondition) (argumentInProof_24 : CuspFormCondition_2) (liftCondition_217 : LiftCondition_42) (hInv : GammaExpCondition_2)
    (finrankInProof_27 : CorollariesCondition_250) (argumentInProof_111 : DifferentiableExpCondition_7) (hDiv : DivisorsCardCondition_2)
    (hCompInProof_12 : CorollariesCondition_174) (argumentInProof_39 : CorollariesCondition_199) (argumentInProof_112 : WeierstrassCurveIsGloballyMinimal_8)
    (hMin : WeierstrassCurveIsGloballyMinimal_2) (subfieldInProof_129 : TendstoNaiveHeightCondition) (hCompInProof_8 : CorollariesCondition_121)
    (stdAddCharInProof_10 : IsOfFinAddOrderCardCondition_2) (argumentInProof_97 : CorollariesCondition_25) (argumentInProof_11 : PrimeConditionIsOfFinAddOrder)
    (argumentInProof_32 : MatrixIsSymmCondition_4) (updateInProof_19 : CorollariesCondition_168) (argumentInProof_23 : CorollariesCondition_108) : WeierstrassCurvePeriodPairCondition_12 :=
  argumentInProof_23 hCoeffInProof_10 xRepInProof_4 hCoeffInProof_14
    (corollariesInProof_244 argumentInProof_43 hconvInProof argumentInProof_9 corollariesInProof_535 argumentInProof_24 liftCondition_217 hInv finrankInProof_27 argumentInProof_111 hDiv hCompInProof_12 argumentInProof_39) argumentInProof_112
    (corollariesInProof_187 hMin subfieldInProof_129 hCompInProof_8) stdAddCharInProof_10
    (corollariesInProof_224 hMin subfieldInProof_129 hCompInProof_8 argumentInProof_97 argumentInProof_11 argumentInProof_32 updateInProof_19)

theorem corollariesInProof_519 (hCoeffInProof_10 : WeierstrassCurveIsGloballyMinimal) (xRepInProof_4 : WeierstrassCurveCondition)
    (hCoeffInProof_14 : WeierstrassCurveCuspFormCondition) (argumentInProof_43 : CuspFormMellinConvergentCondition) (hconvInProof : HasSumPeriodicCondition) (argumentInProof_9 : CuspFormENNRealCondition)
    (corollariesInProof_535 : MeasurableSetOfComplexCondition) (argumentInProof_24 : CuspFormCondition_2) (liftCondition_217 : LiftCondition_42) (hInv : GammaExpCondition_2)
    (finrankInProof_27 : CorollariesCondition_250) (argumentInProof_111 : DifferentiableExpCondition_7) (hDiv : DivisorsCardCondition_2)
    (hCompInProof_12 : CorollariesCondition_174) (argumentInProof_39 : CorollariesCondition_199) (argumentInProof_112 : WeierstrassCurveIsGloballyMinimal_8)
    (hMin : WeierstrassCurveIsGloballyMinimal_2) (subfieldInProof_129 : TendstoNaiveHeightCondition) (hCompInProof_8 : CorollariesCondition_121)
    (stdAddCharInProof_10 : IsOfFinAddOrderCardCondition_2) (argumentInProof_97 : CorollariesCondition_25) (argumentInProof_11 : PrimeConditionIsOfFinAddOrder)
    (argumentInProof_32 : MatrixIsSymmCondition_4) (updateInProof_19 : CorollariesCondition_168) (argumentInProof_23 : CorollariesCondition_108)
    (argumentInProof_20 : WeierstrassCurveMaxCondition) (leMaxRight : CorollariesCondition_242) : WeierstrassCurvePeriodPairCondition_22 :=
  leMaxRight
    (corollariesInProof_379 hCoeffInProof_10 xRepInProof_4 hCoeffInProof_14 argumentInProof_43 hconvInProof argumentInProof_9 corollariesInProof_535 argumentInProof_24 liftCondition_217 hInv finrankInProof_27 argumentInProof_111 hDiv
      hCompInProof_12 argumentInProof_39 argumentInProof_112 hMin subfieldInProof_129 hCompInProof_8 stdAddCharInProof_10 argumentInProof_97 argumentInProof_11 argumentInProof_32 updateInProof_19 argumentInProof_23)
    argumentInProof_20 (corollariesInProof_187 hMin subfieldInProof_129 hCompInProof_8) argumentInProof_97 argumentInProof_11 argumentInProof_32

theorem corollariesInProof_322 (hCoeffInProof_10 : WeierstrassCurveIsGloballyMinimal) (xRepInProof_4 : WeierstrassCurveCondition)
    (hCoeffInProof_11 : WeierstrassCurvePrimeCondition) (hCoeffInProof_14 : WeierstrassCurveCuspFormCondition) (hCoeffInProof_13 : WeierstrassCurvePeriodPairCondition_5) (argumentInProof_43 : CuspFormMellinConvergentCondition)
    (argumentInProof_52 : CuspFormAnalyticOnNhdCondition) (argumentInProof_128 : CorollariesCondition_265) (ihxInProof : PrimeLogCondition)
    (hconvInProof : HasSumPeriodicCondition) (argumentInProof_9 : CuspFormENNRealCondition) (corollariesInProof_535 : MeasurableSetOfComplexCondition) (argumentInProof_24 : CuspFormCondition_2)
    (liftCondition_217 : LiftCondition_42) (hInv : GammaExpCondition_2) (finrankInProof_27 : CorollariesCondition_250)
    (argumentInProof_111 : DifferentiableExpCondition_7) (hDiv : DivisorsCardCondition_2) (hCompInProof_12 : CorollariesCondition_174)
    (argumentInProof_39 : CorollariesCondition_199) (hquotInProof_2 : CorollariesCondition_172) (hMin : WeierstrassCurveIsGloballyMinimal_2)
    (subfieldInProof_129 : TendstoNaiveHeightCondition) (hCompInProof_8 : CorollariesCondition_121) (argumentInProof_97 : CorollariesCondition_25) (argumentInProof_32 : MatrixIsSymmCondition_4)
    (updateInProof_19 : CorollariesCondition_168) (argumentInProof_23 : CorollariesCondition_108) (argumentInProof_20 : WeierstrassCurveMaxCondition)
    (leMaxRight : CorollariesCondition_242) (argumentInProof_112 : QualitativeNaturalAbc → WeierstrassCurveIsGloballyMinimal_8) (argumentInProof_11 : QualitativeNaturalAbc → PrimeConditionIsOfFinAddOrder)
    (stdAddCharInProof_10 : QualitativeNaturalAbc → IsOfFinAddOrderCardCondition_2) : QualitativeNaturalAbcCondition_4 := fun habc ↦
  ⟨corollariesInProof_379 hCoeffInProof_10 xRepInProof_4 hCoeffInProof_14 argumentInProof_43 hconvInProof argumentInProof_9 corollariesInProof_535 argumentInProof_24 liftCondition_217 hInv finrankInProof_27 argumentInProof_111 hDiv
      hCompInProof_12 argumentInProof_39 (argumentInProof_112 habc) hMin subfieldInProof_129 hCompInProof_8 (stdAddCharInProof_10 habc) argumentInProof_97 (argumentInProof_11 habc) argumentInProof_32 updateInProof_19 argumentInProof_23,
    corollariesInProof_483 hCoeffInProof_10 xRepInProof_4 hCoeffInProof_11 hCoeffInProof_14 hCoeffInProof_13 argumentInProof_43 argumentInProof_52 argumentInProof_128 ihxInProof hconvInProof argumentInProof_9
      corollariesInProof_535 argumentInProof_24 liftCondition_217 hInv finrankInProof_27 argumentInProof_111 hDiv hCompInProof_12 argumentInProof_39 (argumentInProof_112 habc) hquotInProof_2,
    corollariesInProof_519 hCoeffInProof_10 xRepInProof_4 hCoeffInProof_14 argumentInProof_43 hconvInProof argumentInProof_9 corollariesInProof_535 argumentInProof_24 liftCondition_217 hInv finrankInProof_27 argumentInProof_111
      hDiv hCompInProof_12 argumentInProof_39 (argumentInProof_112 habc) hMin subfieldInProof_129 hCompInProof_8 (stdAddCharInProof_10 habc) argumentInProof_97 (argumentInProof_11 habc) argumentInProof_32 updateInProof_19 argumentInProof_23
      argumentInProof_20 leMaxRight,
    corollariesInProof_224 hMin subfieldInProof_129 hCompInProof_8 argumentInProof_97 (argumentInProof_11 habc) argumentInProof_32 updateInProof_19⟩

theorem corollariesInProof_408 (hCoeffInProof_10 : WeierstrassCurveIsGloballyMinimal) (xRepInProof_4 : WeierstrassCurveCondition)
    (argumentInProof_43 : CuspFormMellinConvergentCondition) (hconvInProof : HasSumPeriodicCondition) (argumentInProof_9 : CuspFormENNRealCondition) (corollariesInProof_535 : MeasurableSetOfComplexCondition)
    (argumentInProof_24 : CuspFormCondition_2) (liftCondition_217 : LiftCondition_42) (hInv : GammaExpCondition_2)
    (finrankInProof_27 : CorollariesCondition_250) (argumentInProof_111 : DifferentiableExpCondition_7) (hDiv : DivisorsCardCondition_2)
    (hCompInProof_12 : CorollariesCondition_174) (argumentInProof_39 : CorollariesCondition_199) (argumentInProof_20 : WeierstrassCurveMaxCondition)
    (argumentInProof_125 : WeierstrassCurvePeriodPairCondition_3) (modelCondition_11 : CorollariesCondition_253) : WeierstrassCurvePeriodPairCondition_15 :=
  modelCondition_11 hCoeffInProof_10 xRepInProof_4
    (corollariesInProof_244 argumentInProof_43 hconvInProof argumentInProof_9 corollariesInProof_535 argumentInProof_24 liftCondition_217 hInv finrankInProof_27 argumentInProof_111 hDiv hCompInProof_12 argumentInProof_39) argumentInProof_20
    argumentInProof_125

theorem corollariesInProof_493 (hMin : WeierstrassCurveIsGloballyMinimal_2) (subfieldInProof_129 : TendstoNaiveHeightCondition)
    (hCompInProof_8 : CorollariesCondition_121) (argumentInProof_97 : CorollariesCondition_25) (argumentInProof_11 : PrimeConditionIsOfFinAddOrder)
    (argumentInProof_32 : MatrixIsSymmCondition_4) (leMaxRight : CorollariesCondition_106) : WeierstrassCurveIsGloballyMinimal_20 :=
  leMaxRight (corollariesInProof_187 hMin subfieldInProof_129 hCompInProof_8) argumentInProof_97 argumentInProof_11 argumentInProof_32

end Corollaries
