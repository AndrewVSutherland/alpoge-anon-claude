module
public import P.SzpiroConjecture.ModularParametrization.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement

theorem corollariesInProof_243 (hconvInProof : WeierstrassCurveTranscendental) (hSub : PolynomialTranscendentalCondition)
    (leMaxRight : PrimeWeierstrassCurveCondition_25) (hconstInProof_2 : WeierstrassCurvePrimeCondition_9) (filterInProof_55 : CorollariesCondition_140) : WeierstrassCurvePrimeCondition_7 :=
  filterInProof_55 hconvInProof hSub leMaxRight hconstInProof_2

theorem corollariesInProof_261 (hconvInProof : WeierstrassCurveTranscendental) (hSub : PolynomialTranscendentalCondition)
    (leMaxRight : PrimeWeierstrassCurveCondition_25) (hconstInProof_2 : WeierstrassCurvePrimeCondition_9) (filterInProof_55 : CorollariesCondition_140) (hBad : WeierstrassCurvePrimeCondition_6)
    (hCoeffInProof_11 : CorollariesCondition_179) : WeierstrassCurvePrimeCondition :=
  hCoeffInProof_11 (corollariesInProof_243 hconvInProof hSub leMaxRight hconstInProof_2 filterInProof_55) hBad

theorem corollariesInProof_292 (hCoeffInProof_11 : WeierstrassCurvePrimeCondition) (xRepInProof_4 : CorollariesCondition_259) :
    WeierstrassCurveCondition :=
  xRepInProof_4 hCoeffInProof_11

theorem corollariesInProof_222 (hTypeInProof_12 : WeierstrassCurveConstantCoeff) (hTypeInProof_9 : CorollariesCondition_115) : WeierstrassCurvePrimeCondition_5 :=
  hTypeInProof_9 hTypeInProof_12

theorem hTypeInProof_4 (hTypeInProof_12 : WeierstrassCurveConstantCoeff) (hTypeInProof_19 : WeierstrassCurveCondition_2)
    (hAdd : WeierstrassCurveCondition_3) (hunitInProof_4 : WeierstrassCurveInjectiveCondition_2) (hclosedInProof : WeierstrassCurveInjectiveCondition)
    (hconvInProof : WeierstrassCurveTranscendental) (hSub : PolynomialTranscendentalCondition) (leMaxRight : PrimeWeierstrassCurveCondition_25)
    (hconstInProof_2 : WeierstrassCurvePrimeCondition_9) (filterInProof_55 : CorollariesCondition_140) (hBad : WeierstrassCurvePrimeCondition_6) (hTypeInProof_9 : CorollariesCondition_115)
    (hType : CorollariesCondition_200) : WeierstrassCurveCondition_4 :=
  hType hTypeInProof_19 hAdd hunitInProof_4 hclosedInProof (corollariesInProof_243 hconvInProof hSub leMaxRight hconstInProof_2 filterInProof_55) hBad
    (corollariesInProof_222 hTypeInProof_12 hTypeInProof_9)

theorem hTypeInProof_7 (hTypeInProof_12 : WeierstrassCurveConstantCoeff) (hTypeInProof_19 : WeierstrassCurveCondition_2)
    (hAdd : WeierstrassCurveCondition_3) (hTypeInProof_8 : CharZeroWeierstrassCurveCondition_4) (hunitInProof_4 : WeierstrassCurveInjectiveCondition_2)
    (hclosedInProof : WeierstrassCurveInjectiveCondition) (hconvInProof : WeierstrassCurveTranscendental) (hSub : PolynomialTranscendentalCondition)
    (leMaxRight : PrimeWeierstrassCurveCondition_25) (hconstInProof_2 : WeierstrassCurvePrimeCondition_9) (filterInProof_55 : CorollariesCondition_140) (hBad : WeierstrassCurvePrimeCondition_6)
    (hTypeInProof_9 : CorollariesCondition_115) (hType : CorollariesCondition_200) (hTypeInProof_13 : CorollariesCondition_219) : WeierstrassCurveConstantCoeff_2 :=
  hTypeInProof_13 hTypeInProof_12 hTypeInProof_8
    (hTypeInProof_4 hTypeInProof_12 hTypeInProof_19 hAdd hunitInProof_4 hclosedInProof hconvInProof hSub leMaxRight hconstInProof_2 filterInProof_55 hBad hTypeInProof_9
      hType)

theorem hTypeInProof_3 (hTypeInProof_12 : WeierstrassCurveConstantCoeff) (hTypeInProof_19 : WeierstrassCurveCondition_2)
    (hAdd : WeierstrassCurveCondition_3) (hTypeInProof_8 : CharZeroWeierstrassCurveCondition_4) (hunitInProof_4 : WeierstrassCurveInjectiveCondition_2)
    (hclosedInProof : WeierstrassCurveInjectiveCondition) (hconvInProof : WeierstrassCurveTranscendental) (hSub : PolynomialTranscendentalCondition)
    (leMaxRight : PrimeWeierstrassCurveCondition_25) (hconstInProof_2 : WeierstrassCurvePrimeCondition_9) (filterInProof_55 : CorollariesCondition_140) (hBad : WeierstrassCurvePrimeCondition_6)
    (hCoeffInProof_11 : CorollariesCondition_179) (hTypeInProof_9 : CorollariesCondition_115) (hType : CorollariesCondition_200) (hTypeInProof_13 : CorollariesCondition_219)
    (hCoeffInProof_10 : WeierstrassCurvePowerSeriesCondition) (typCondition_2 : WeierstrassCurvePeriodPairCondition_14) (xRepInProof_4 : CorollariesCondition_259)
    (hTypeInProof_14 : CorollariesCondition_268) : WeierstrassCurvePeriodPairCondition_6 :=
  hTypeInProof_14
    (hTypeInProof_7 hTypeInProof_12 hTypeInProof_19 hAdd hTypeInProof_8 hunitInProof_4 hclosedInProof hconvInProof hSub leMaxRight hconstInProof_2 filterInProof_55 hBad hTypeInProof_9
      hType hTypeInProof_13)
    hCoeffInProof_10 typCondition_2 hTypeInProof_8 hTypeInProof_12
    (corollariesInProof_292 (corollariesInProof_261 hconvInProof hSub leMaxRight hconstInProof_2 filterInProof_55 hBad hCoeffInProof_11) xRepInProof_4)

end Corollaries
