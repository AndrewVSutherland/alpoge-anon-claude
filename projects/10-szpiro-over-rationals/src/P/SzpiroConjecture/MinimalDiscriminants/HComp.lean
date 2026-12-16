module
public import P.SzpiroConjecture.MinimalDiscriminants.TwoCubic

@[expose] public section

namespace Corollaries

open AbcStatement

theorem corollariesInProof_303 (hInt : WeierstrassCurveIntegrableCondition) (finrankLog_3 : CorollariesCondition_252) : WeierstrassCurveMaxCondition_2 :=
  finrankLog_3 hInt

theorem corollariesInProof_265 (hInt : WeierstrassCurveIntegrableOn) (finrankLog_3 : CorollariesCondition_70) :
    WeierstrassCurveMaxCondition :=
  finrankLog_3 hInt

theorem corollariesInProof_266 (formHeightCoeff : PeriodPairIccCondition) (hCompInProof_8 : CorollariesCondition_60) :
    WeierstrassCurvePeriodPairCondition_3 :=
  hCompInProof_8 formHeightCoeff

theorem corollariesInProof_193 (formHeightCoeff : PeriodPairIccCondition) (hCompInProof_8 : CorollariesCondition_60)
    (argumentInProof_15 : CorollariesCondition_65) : WeierstrassCurvePeriodPairCondition_4 :=
  argumentInProof_15 (hCompInProof_8 formHeightCoeff)

theorem corollariesInProof_305 (hCompInProof_21 : WeierstrassCurveIntegrableCondition) (hCompInProof_18 : CorollariesCondition_252)
    (hCompInProof_19 : WeierstrassCurveIntegrableOn) (hCompInProof_17 : CorollariesCondition_70) (formHeightCoeff : PeriodPairIccCondition)
    (hCompInProof_8 : CorollariesCondition_60) (hDiv : DivisorsCardCondition_2) (leMaxRight : QualitativeNaturalAbcCondition)
    (hCompInProof_14 : CorollariesCondition_78) : QualitativeNaturalAbcCondition_6 :=
  fun habc ↦ hCompInProof_14 (hCompInProof_18 hCompInProof_21) (hCompInProof_17 hCompInProof_19) (hCompInProof_8 formHeightCoeff) hDiv (leMaxRight habc)

theorem hCompInProof_5 (hCompInProof_21 : WeierstrassCurveIntegrableCondition) (hCompInProof_18 : CorollariesCondition_252)
    (hComp : CorollariesCondition_215) : NumberFieldWeierstrassCurveCondition_22 :=
  hComp (hCompInProof_18 hCompInProof_21)

theorem corollariesInProof_247 (rpowNonneg_2 : NumberFieldHeightOneSpectrum_18) (boundsInProof : CorollariesCondition_21)
    (argumentInProof_13 : NumberFieldWeierstrassCurveCondition_9) (argumentInProof_45 : NumberFieldWeierstrassCurveCondition_10) (hCompInProof_16 : NumberFieldWeierstrassCurveCondition_55)
    (hunitInProof_6 : CorollariesCondition_85) : NumberFieldWeierstrassCurveCondition_15 :=
  hunitInProof_6 (boundsInProof rpowNonneg_2) argumentInProof_13 argumentInProof_45 hCompInProof_16

theorem uniformCondition_7 (hCompInProof_21 : WeierstrassCurveIntegrableCondition) (hCompInProof_18 : CorollariesCondition_252)
    (hComp : CorollariesCondition_215) (rpowNonneg_2 : NumberFieldHeightOneSpectrum_18) (boundsInProof : CorollariesCondition_21)
    (argumentInProof_13 : NumberFieldWeierstrassCurveCondition_9) (argumentInProof_45 : NumberFieldWeierstrassCurveCondition_10) (hCompInProof_16 : NumberFieldWeierstrassCurveCondition_55)
    (hunitInProof_6 : CorollariesCondition_85) (hCompInProof_14 : UniformConditionCondition) : UniformCondition_5 :=
  (hCompInProof_14 (corollariesInProof_247 rpowNonneg_2 boundsInProof argumentInProof_13 argumentInProof_45 hCompInProof_16 hunitInProof_6)
    (hCompInProof_5 hCompInProof_21 hCompInProof_18 hComp)).1

theorem hCompInProof_3 (hCompInProof_21 : WeierstrassCurveIntegrableCondition) (hCompInProof_18 : CorollariesCondition_252)
    (hComp : CorollariesCondition_215) (rpowNonneg_2 : NumberFieldHeightOneSpectrum_18) (boundsInProof : CorollariesCondition_21)
    (argumentInProof_13 : NumberFieldWeierstrassCurveCondition_9) (argumentInProof_45 : NumberFieldWeierstrassCurveCondition_10) (hCompInProof_16 : NumberFieldWeierstrassCurveCondition_55)
    (hunitInProof_6 : CorollariesCondition_85) (hCompInProof_14 : UniformConditionCondition) : CorollariesCondition_129 :=
  (hCompInProof_14 (corollariesInProof_247 rpowNonneg_2 boundsInProof argumentInProof_13 argumentInProof_45 hCompInProof_16 hunitInProof_6)
    (hCompInProof_5 hCompInProof_21 hCompInProof_18 hComp)).2

theorem corollariesInProof_277 (hCompInProof_21 : WeierstrassCurveIntegrableCondition) (hCompInProof_18 : CorollariesCondition_252)
    (hInt : NaturalInequalityAtCondition_2) (rpowNonneg_3 : CorollariesCondition_15) (rpowNonneg_2 : WeierstrassCurveIsGloballyMinimal_2)
    (isIntegralInProof_181 : CorollariesCondition_19) (hTop : NaturalInequalityAtCondition_17) : NaturalInequalityAtWeierstrass_3 :=
  hTop (hCompInProof_18 hCompInProof_21) fun ε K hε hε' hK h ↦
    isIntegralInProof_181 ε K hε hε' hK rpowNonneg_2 (rpowNonneg_3 ε K hε hε' hK (hInt ε K h))

theorem corollariesInProof_189 (hCompInProof_21 : WeierstrassCurveIntegrableCondition) (hCompInProof_18 : CorollariesCondition_252)
    (hCompInProof_20 : WeierstrassCurveCurveAreaCondition) (leMaxRight : CorollariesCondition_127) (hCompInProof_15 : CoprimeWeierstrassCurveCondition_2)
    (hCompInProof_11 : QualitativeNaturalAbcCondition_7) : QualitativeNaturalAbcCondition_16 :=
  fun h ↦ hCompInProof_11 hCompInProof_15 (leMaxRight (hCompInProof_18 hCompInProof_21) hCompInProof_20 h)

theorem qualitativeNaturalAbcIff (expIdentity_35 : QualitativeNaturalAbcCondition_6) (hCompInProof_12 : QualitativeNaturalAbcCondition_16) :
    QualitativeNaturalAbc ↔ WeierstrassCurveIsGloballyMinimal_5 :=
  ⟨fun h ↦ (expIdentity_35 h).1, hCompInProof_12⟩

theorem corollariesInProof_338 (hCompInProof_9 : PeriodPairLatticeCondition) (argumentInProof_15 : CorollariesCondition_191) :
    WeierstrassCurvePeriodPairCondition_16 :=
  argumentInProof_15 hCompInProof_9

theorem hCompInProof_4 (hCompInProof_21 : WeierstrassCurveIntegrableCondition) (hCompInProof_18 : CorollariesCondition_252)
    (hCompInProof_20 : WeierstrassCurveCurveAreaCondition) (hComp : CorollariesCondition_83) : NumberFieldWeierstrassCurveCondition_79 :=
  hComp (hCompInProof_18 hCompInProof_21) hCompInProof_20

end Corollaries
