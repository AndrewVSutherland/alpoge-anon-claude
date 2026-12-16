module
public import P.SzpiroConjecture.LSeriesBounds.Corollaries
public import P.SzpiroConjecture.LSeriesBounds.NeZeroDifferentiable
public import P.SzpiroConjecture.LSeriesBounds.LiftCondition
public import P.SzpiroConjecture.LSeriesBounds.MaxGamma
public import P.SzpiroConjecture.LSeriesBounds.FactorialExp
public import P.SzpiroConjecture.LSeriesBounds.AbsNonnegLeAbsSelf
public import P.SzpiroConjecture.LSeriesBounds.MinLtMin
public import P.SzpiroConjecture.LSeriesBounds.MaxFactorial
public import P.SzpiroConjecture.LSeriesBounds.ModularGroupLIdentity
public import P.SzpiroConjecture.LSeriesBounds.ChebyshevNonnegLog
public import P.SzpiroConjecture.LSeriesBounds.HCoeff2
public import P.SzpiroConjecture.LSeriesBounds.SumIdentity
public import P.SzpiroConjecture.LSeriesBounds.HsizeHbound
public import P.SzpiroConjecture.LSeriesBounds.HdiscHsize
public import P.SzpiroConjecture.LSeriesBounds.HCoeffHCmax
public import P.SzpiroConjecture.LSeriesBounds.LogMulPos2
public import P.SzpiroConjecture.LSeriesBounds.HCoeffMax
public import P.SzpiroConjecture.LSeriesBounds.HCoeffSubgroupEquiv
public import P.SzpiroConjecture.LSeriesBounds.LogMulPos
public import P.SzpiroConjecture.LSeriesBounds.WeierstrassCurveAffine
public import P.SzpiroConjecture.LSeriesBounds.WeierstrassCurveMapC
public import P.SzpiroConjecture.LSeriesBounds.HCoeff
public import P.SzpiroConjecture.ModularParametrization.IcoIciOneBound
public import P.SzpiroConjecture.MinimalDiscriminants.HComp2
public import P.SzpiroConjecture.CanonicalHeightBounds.HaffineLogLogHdisc

@[expose] public section

namespace Corollaries

open AbcStatement

theorem icoIci_5 : CuspFormExpCondition_2 :=
  corollariesInProof_207 neZeroDifferentiable icoIci
    (ofComplexInProof_4 icoIci injOnOfComplex) injOnOfComplex icoIciErrImp
    liftCondition_96 maxGamma factorialExp

theorem icoIci_4 : CuspFormIteratedDerivCondition_2 :=
  corollariesInProof_244 neZeroDifferentiable icoIci
    (ofComplexInProof_4 icoIci injOnOfComplex) injOnOfComplex icoIciErrImp
    liftCondition_96 maxGamma factorialExp absNonnegLeAbsSelf
    maxEqZeroOrPos minLtMin_5 maxFactorial_5

theorem corollariesHsizeHbound : WeierstrassCurveIsGloballyMinimal_11 :=
  corollariesInProof_187 cRelationKey powIdentityAddIdentity.1 hsizeHbound

theorem hcontContinuous_2 : WeierstrassCurveMaxCondition :=
  maxMaxPos hcontContinuous

theorem corollariesInProof_34 : WeierstrassCurvePeriodPairCondition_3 :=
  maxLeMaxOfLeLeft weierstrassPExceptAnalyticAt

theorem icoIciSumIdentity : QualitativeNaturalAbcCondition_4 :=
  corollariesInProof_322 baseChangeLFunction corollariesCorollariesPrime corollariesPrime_2
    corollariesPrime corollariesPrimeHconstLat neZeroDifferentiable neZeroSummable
    modularGroupLIdentity chebyshevNonnegLog icoIci
    (ofComplexInProof_4 icoIci injOnOfComplex) injOnOfComplex icoIciErrImp
    liftCondition_96 maxGamma factorialExp absNonnegLeAbsSelf
    maxEqZeroOrPos minLtMin_5 maxFactorial_5 hCoeffInProof_2
    cRelationKey powIdentityAddIdentity.1 hsizeHbound powIdentityAddIdentity.2.2.1
    sumIdentity_160 hdiscHsize hCoeffHCmax hcontContinuous_2
    logMulPos_3 (fun habc ↦ (hcontContinuous_5 habc).2.1)
    (fun habc ↦ hpropHdetHsubDepth (oneBound_152 habc))
    (fun habc ↦ rangeFilter_35 (oneBound_152 habc))

theorem icoIciHcontContinuous : WeierstrassCurvePeriodPairCondition_15 :=
  hCoeffMax baseChangeLFunction corollariesCorollariesPrime icoIci_4
    hcontContinuous_2 corollariesInProof_34

theorem icoIci_3 : WeierstrassCurvePeriodPairCondition_25 :=
  hCoeffSubgroupEquiv baseChangeLFunction corollariesCorollariesPrime corollariesPrimeHconstLat
    icoIci_2 icoIciErrImp corollariesInProof_81

theorem oneBoundSumIdentity (habc : QualitativeNaturalAbc) : WeierstrassCurveIsGloballyMinimal_20 :=
  logMulPos_5 corollariesHsizeHbound powIdentityAddIdentity.2.2.1
    (hpropHdetHsubDepth (oneBound_152 habc)) sumIdentity_160

theorem corollariesInProof_439 : WeierstrassCurvePeriodPairCondition_23 :=
  weierstrassCurveMapC derivWeierstrassPDerivWeierstrass weierstrassPExceptAnalyticAt

theorem corollariesInProof_152 : WeierstrassCurveCuspFormCondition_2 :=
  corollariesInProof_308 neZeroDifferentiable neZeroSummable modularGroupLIdentity

theorem hCoeffIcoIci : QualitativeNaturalAbcCondition_35 := fun habc ↦
  ⟨hCoeffInProof_4 baseChangeLFunction corollariesCorollariesPrime corollariesPrime_2
      corollariesPrime corollariesPrimeHconstLat corollariesInProof_152 chebyshevNonnegLog
      icoIci_4 (hcontContinuous_5 habc).2.1 corollariesHsizeHbound
      (rangeFilter_35 (oneBound_152 habc))
      (corollariesInProof_224 cRelationKey powIdentityAddIdentity.1 hsizeHbound
        powIdentityAddIdentity.2.2.1 (hpropHdetHsubDepth (oneBound_152 habc))
        sumIdentity_160 hdiscHsize),
    oneBoundSumIdentity habc⟩

end Corollaries
