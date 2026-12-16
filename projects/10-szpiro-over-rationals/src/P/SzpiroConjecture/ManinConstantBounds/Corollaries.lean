module
public import P.SzpiroConjecture.FixedLocusForms.CorollariesCondition
public import P.SzpiroConjecture.ManinConstantBounds.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement

theorem corollariesInProof_344 (argumentInProof_37 : HasSumPeriodicCondition) (hDiv : DivisorsCardCondition_2)
    (argumentInProof_25 : CorollariesCondition_105) : OddAnalyticOnNhdCondition :=
  argumentInProof_25 argumentInProof_37 hDiv

theorem corollariesInProof_478 (argumentInProof_37 : HasSumPeriodicCondition) (corollariesInProof_535 : MeasurableSetOfComplexCondition) (argumentInProof_9 : CorollariesCondition_128) :
    CuspFormENNRealCondition :=
  argumentInProof_9 argumentInProof_37 corollariesInProof_535

theorem corollariesInProof_487 (corollariesInProof_535 : MeasurableSetOfComplexCondition) (hRootInProof_8 : CardNcardCondition) (argumentInProof_83 : CorollariesCondition_203)
    (cardCondition_64 : ErrLogConditionCondition) : CuspFormTotientCondition :=
  cardCondition_64 hRootInProof_8 (argumentInProof_83 corollariesInProof_535)

theorem corollariesInProof_208 (corollariesInProof_535 : MeasurableSetOfComplexCondition) (argumentInProof_37 : HasSumPeriodicCondition) (hDiv : DivisorsCardCondition_2)
    (argumentInProof_25 : CorollariesCondition_105) (argumentInProof_9 : CorollariesCondition_128) (hRootInProof_8 : CardNcardCondition) (argumentInProof_83 : CorollariesCondition_203)
    (cardCondition_64 : ErrLogConditionCondition) (argumentInProof_24 : CorollariesCondition_245) : CuspFormCondition_2 :=
  argumentInProof_24 (corollariesInProof_344 argumentInProof_37 hDiv argumentInProof_25) (corollariesInProof_478 argumentInProof_37 corollariesInProof_535 argumentInProof_9)
    (corollariesInProof_487 corollariesInProof_535 hRootInProof_8 argumentInProof_83 cardCondition_64) hDiv

theorem corollariesInProof_201 (argumentInProof_52 : CuspFormAnalyticOnNhdCondition) (corollariesInProof_535 : MeasurableSetOfComplexCondition)
    (argumentInProof_37 : HasSumPeriodicCondition) (argumentInProof_9 : CorollariesCondition_128) (argumentInProof_51 : CorollariesCondition_267) (hMulDistinct_3 : CorollariesCondition_251)
    (argumentInProof_15 : IsOpenDifferentiableOnCondition_5) (argumentInProof_106 : PeriodPairAEMeasurableCondition) (argumentInProof_113 : CorollariesCondition_119) :
    CuspFormPeriodPairCondition :=
  argumentInProof_113 argumentInProof_52 (argumentInProof_51 argumentInProof_52) (hMulDistinct_3 argumentInProof_52) argumentInProof_15 argumentInProof_106 (corollariesInProof_478 argumentInProof_37 corollariesInProof_535 argumentInProof_9)

theorem corollariesInProof_211 (argumentInProof_52 : CuspFormAnalyticOnNhdCondition) (corollariesInProof_535 : MeasurableSetOfComplexCondition)
    (argumentInProof_37 : HasSumPeriodicCondition) (argumentInProof_9 : CorollariesCondition_128) (argumentInProof_51 : CorollariesCondition_267) (hMulDistinct_3 : CorollariesCondition_251)
    (argumentInProof_15 : IsOpenDifferentiableOnCondition_5) (argumentInProof_106 : PeriodPairAEMeasurableCondition) (argumentInProof_113 : CorollariesCondition_119)
    (argumentInProof_44 : CorollariesCondition_166) : CuspFormPeriodPairCondition_2 :=
  argumentInProof_44 argumentInProof_52 argumentInProof_15 argumentInProof_106 (corollariesInProof_478 argumentInProof_37 corollariesInProof_535 argumentInProof_9)
    (corollariesInProof_201 argumentInProof_52 corollariesInProof_535 argumentInProof_37 argumentInProof_9 argumentInProof_51 hMulDistinct_3 argumentInProof_15 argumentInProof_106 argumentInProof_113)

theorem corollariesInProof_324 (hCoeffInProof_11 : WeierstrassCurvePrimeCondition) (argumentInProof_38 : PrimeRangeCondition_2)
    (ihxInProof : CorollariesCondition_113) (argumentInProof_33 : CorollariesCondition_247) (hCoeffInProof_14 : CorollariesCondition_158) :
    WeierstrassCurveCuspFormCondition :=
  hCoeffInProof_14 hCoeffInProof_11 (ihxInProof argumentInProof_38) (argumentInProof_33 argumentInProof_38 (ihxInProof argumentInProof_38))

theorem corollariesInProof_258 (argumentInProof_52 : CuspFormAnalyticOnNhdCondition) (schemeCondition_5 : PrimeEquivCondition) (hCoeffInProof_11 : WeierstrassCurvePrimeCondition)
    (argumentInProof_87 : CorollariesCondition_151) : WeierstrassCurveCuspFormCondition_3 :=
  argumentInProof_87 argumentInProof_52 schemeCondition_5 hCoeffInProof_11

theorem corollariesInProof_271 (argumentInProof_126 : AnalyticOnNhdMetricCondition_3) (argumentInProof_114 : PowerSeriesCardCondition_2)
    (sigmaInProof_5 : HasSumPeriodicCondition_3) (skelInProof_11 : MeromorphicOnMetricCondition_2) (dualInProof_84 : InjectiveCountableCondition)
    (argumentInProof_110 : CorollariesCondition_42) : InjectiveCountableCondition_2 :=
  argumentInProof_110 argumentInProof_126 argumentInProof_114 sigmaInProof_5 skelInProof_11 dualInProof_84

theorem corollariesInProof_185 (argumentInProof_110 : InjectiveCountableCondition_2) (argumentInProof_117 : CorollariesCondition_80) :
    CountableCardCondition_2 :=
  argumentInProof_117 argumentInProof_110

theorem countableCondition_2 (cardCondition_61 : HasSumPeriodicCondition_4) (dvdTrans_6 : CorollariesCondition_32)
    (powLePowRight_3 : CountableConditionCondition_2) : CountableCondition_2 :=
  powLePowRight_3 cardCondition_61 dvdTrans_6

theorem countableCondition_3 (argumentInProof_110 : InjectiveCountableCondition_2) (argumentInProof_117 : CorollariesCondition_80)
    (cardCondition_61 : HasSumPeriodicCondition_4) (dvdTrans_6 : CorollariesCondition_32) (powLePowRight_3 : CountableConditionCondition_2)
    (dualInProof_78 : CardCondition_28) (argumentInProof_41 : WeierstrassCurvePeriodPairCondition_8) (hTypeInProof_13 : WeierstrassCurvePeriodPairCondition_6) (argumentInProof_52 : CuspFormAnalyticOnNhdCondition)
    (argumentInProof_67 : CountableConditionCardCondition) : WeierstrassCurvePeriodPairCondition_19 :=
  argumentInProof_67 (corollariesInProof_185 argumentInProof_110 argumentInProof_117) (countableCondition_2 cardCondition_61 dvdTrans_6 powLePowRight_3)
    dualInProof_78 argumentInProof_41 hTypeInProof_13 argumentInProof_52

theorem corollariesInProof_289 (argumentInProof_67 : WeierstrassCurvePeriodPairCondition_19) (argumentInProof_87 : WeierstrassCurveCuspFormCondition_3)
    (argumentInProof_52 : CuspFormAnalyticOnNhdCondition) (hCoeffInProof_13 : CorollariesCondition_93) : WeierstrassCurvePeriodPairCondition_5 :=
  hCoeffInProof_13 argumentInProof_67 argumentInProof_87 argumentInProof_52

theorem corollariesInProof_375 (hCoeffInProof_10 : WeierstrassCurveIsGloballyMinimal) (xRepInProof_4 : WeierstrassCurveCondition)
    (hCoeffInProof_14 : WeierstrassCurveCuspFormCondition) (hCoeffInProof_13 : WeierstrassCurvePeriodPairCondition_5) (argumentInProof_113 : CuspFormPeriodPairCondition)
    (argumentInProof_24 : CuspFormCondition_2) (argumentInProof_15 : WeierstrassCurvePeriodPairCondition_4) (argumentInProof_55 : WeierstrassCurveIsGloballyMinimal_3)
    (argumentInProof_59 : CorollariesCondition_270) : WeierstrassCurvePeriodPairCondition_10 :=
  argumentInProof_59 hCoeffInProof_10 xRepInProof_4 hCoeffInProof_14 hCoeffInProof_13 argumentInProof_113 argumentInProof_24 argumentInProof_15 argumentInProof_55

theorem corollariesInProof_210 (hCoeffInProof_10 : WeierstrassCurveIsGloballyMinimal) (xRepInProof_4 : WeierstrassCurveCondition)
    (hCoeffInProof_14 : WeierstrassCurveCuspFormCondition) (hCoeffInProof_13 : WeierstrassCurvePeriodPairCondition_5) (argumentInProof_113 : CuspFormPeriodPairCondition)
    (argumentInProof_24 : CuspFormCondition_2) (argumentInProof_15 : WeierstrassCurvePeriodPairCondition_4) (argumentInProof_55 : QualitativeNaturalAbcCondition)
    (argumentInProof_59 : CorollariesCondition_270) : QualitativeNaturalAbcCondition_3 :=
  fun habc ↦
    corollariesInProof_375 hCoeffInProof_10 xRepInProof_4 hCoeffInProof_14 hCoeffInProof_13 argumentInProof_113 argumentInProof_24 argumentInProof_15 (argumentInProof_55 habc) argumentInProof_59

end Corollaries
