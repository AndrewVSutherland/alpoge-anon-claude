module
public import P.SzpiroConjecture.CanonicalHeightBounds.HEHaffine
public import P.SzpiroConjecture.CanonicalHeightBounds.CorollariesCondition2
public import P.SzpiroConjecture.CanonicalHeightBounds.HzeroWeierstrassCurve
public import P.SzpiroConjecture.CanonicalHeightBounds.LogMaxHstep
public import P.SzpiroConjecture.CanonicalHeightBounds.PowIdentityAddIdentity
public import P.SzpiroConjecture.CanonicalHeightBounds.NormPosIffEqOrNe
public import P.SzpiroConjecture.CanonicalHeightBounds.GcdGcdDvdLeft
public import P.SzpiroConjecture.CanonicalHeightBounds.OneNeZeroXRep
public import P.SzpiroConjecture.CanonicalHeightBounds.NotIsCoprimeZeroZero
public import P.SzpiroConjecture.CanonicalHeightBounds.PowDivisibilityPowLePowRight
public import P.SzpiroConjecture.CanonicalHeightBounds.PrimePadicValInt
public import P.SzpiroConjecture.CanonicalHeightBounds.HpropHdet
public import P.SzpiroConjecture.CanonicalHeightBounds.MaxLogMax
public import P.SzpiroConjecture.CanonicalHeightBounds.CastRingHomMvPolynomial
public import P.SzpiroConjecture.CanonicalHeightBounds.Corollaries4
public import P.SzpiroConjecture.CanonicalHeightBounds.LogLogMax
public import P.SzpiroConjecture.CanonicalHeightBounds.SubmoduleExtSublatticeSub
public import P.SzpiroConjecture.CanonicalHeightBounds.HaffineLog
public import P.SzpiroConjecture.CanonicalHeightBounds.LogMaxSubset
public import P.SzpiroConjecture.CanonicalHeightBounds.OnePosLog
public import P.SzpiroConjecture.CanonicalHeightBounds.PrimePadicValuation
public import P.SzpiroConjecture.CanonicalHeightBounds.TotalWeightLog
public import P.SzpiroConjecture.CanonicalHeightBounds.HsubDepth
public import P.SzpiroConjecture.CanonicalHeightBounds.GcdDvdLeftGcdDvdRight
public import P.SzpiroConjecture.CanonicalHeightBounds.SubEqAddNeg
public import P.SzpiroConjecture.CanonicalHeightBounds.AddEquivOfBijective
public import P.SzpiroConjecture.CanonicalHeightBounds.PushNot
public import P.SzpiroConjecture.CanonicalHeightBounds.Corollaries
public import P.SzpiroConjecture.CanonicalHeightBounds.LogHdisc
public import P.SzpiroConjecture.CanonicalHeightBounds.RangeFilter
public import P.SzpiroConjecture.CanonicalHeightBounds.HDPowIdentity
public import P.SzpiroConjecture.CanonicalHeightBounds.Corollaries3

@[expose] public section

namespace Corollaries

theorem hpropHdetHsubDepth (h : PrimeConditionMaxCondition_2) : PrimeConditionIsOfFinAddOrder :=
  hEInProof_3 powIdentityAddIdentity oneNeZeroXRep gcdGcdDvdLeft
    normPosIffEqOrNe castRingHomMvPolynomial_2 hpropHdet
    powDivisibilityPowLePowRight gcdDvdLeftGcdDvdRight maxLogMax
    primePadicValInt notIsCoprimeZeroZero logMaxHstep
    subEqAddNeg_3 hsubDepth hzeroWeierstrassCurve
    primePadicValuation onePosLog submoduleExtSublatticeSub
    (corollariesInProof_281 powIdentityAddIdentity.1 logMaxSubset) h

theorem corollariesInProof_527 (h : PrimeConditionMaxCondition_2) : PrimeConditionIsOfFinAddOrder_9 :=
  logLogMax (hpropHdetHsubDepth h)

theorem hpropHdetHsubDepth_2 (h : PrimeConditionMaxCondition_2) : IsOfFinAddOrderAddOrderOfCondition_2 :=
  primeConditionFrame powIdentityAddIdentity oneNeZeroXRep gcdGcdDvdLeft
    normPosIffEqOrNe castRingHomMvPolynomial_2 hpropHdet
    powDivisibilityPowLePowRight gcdDvdLeftGcdDvdRight maxLogMax
    primePadicValInt notIsCoprimeZeroZero logMaxHstep
    subEqAddNeg_3 hsubDepth hzeroWeierstrassCurve
    primePadicValuation onePosLog corollariesInProof_272
    corollariesInProof_126 pushNotInProof_7 hDPowIdentity_2 h

theorem rangeFilter_35 (h : PrimeConditionMaxCondition_2) : IsOfFinAddOrderCardCondition_2 :=
  rangeFilter_34 oneNeZeroXRep (hpropHdetHsubDepth_2 h)

theorem rangeFilter_36 (h : PrimeConditionMaxCondition_2) (hL : LogMaxCondition_2) :
    PrimeConditionAddSubgroupCondition_2 :=
  corollariesInProof_330 hL (hpropHdetHsubDepth h)
    (logMaxHstep powIdentityAddIdentity.1 oneNeZeroXRep gcdGcdDvdLeft
      normPosIffEqOrNe)
    powIdentityAddIdentity.2.2.1 powIdentityAddIdentity.2.1 (rangeFilter_35 h)

theorem haffineLogLogHdisc (hM : WeierstrassCurveIsGloballyMinimal_2) (h : PrimeConditionMaxCondition_2) :
    WeierstrassCurveIsGloballyMinimal_24 :=
  haffineLog (hpropHdetHsubDepth h)
    (logHdisc hM addEquivOfBijective_2) powIdentityAddIdentity
    totalWeightLog

end Corollaries
