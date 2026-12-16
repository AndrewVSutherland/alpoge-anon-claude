module
public import P.SzpiroConjecture.ExplicitConstants.LogCondition
public import P.SzpiroConjecture.CanonicalHeightBounds.HEHaffine
public import P.SzpiroConjecture.CanonicalHeightBounds.PowIdentityAddIdentity
public import P.SzpiroConjecture.CanonicalHeightBounds.OneNeZeroXRep
public import P.SzpiroConjecture.CanonicalHeightBounds.GcdGcdDvdLeft
public import P.SzpiroConjecture.CanonicalHeightBounds.CastRingHomMvPolynomial
public import P.SzpiroConjecture.CanonicalHeightBounds.HpropHdet
public import P.SzpiroConjecture.CanonicalHeightBounds.PowDivisibilityPowLePowRight
public import P.SzpiroConjecture.CanonicalHeightBounds.GcdDvdLeftGcdDvdRight
public import P.SzpiroConjecture.CanonicalHeightBounds.PrimePadicValInt
public import P.SzpiroConjecture.CanonicalHeightBounds.SubEqAddNeg
public import P.SzpiroConjecture.CanonicalHeightBounds.HsubDepth
public import P.SzpiroConjecture.CanonicalHeightBounds.HzeroWeierstrassCurve
public import P.SzpiroConjecture.CanonicalHeightBounds.PrimePadicValuation
public import P.SzpiroConjecture.CanonicalHeightBounds.Corollaries
public import P.SzpiroConjecture.CanonicalHeightBounds.PushNot
public import P.SzpiroConjecture.CanonicalHeightBounds.AddEquivOfBijective
public import P.SzpiroConjecture.CanonicalHeightBounds.TotalWeightLog
public import P.SzpiroConjecture.MinimalDiscriminants.CRelationKey

@[expose] public section

namespace Corollaries

theorem primeCondition_14 : PrimeCondition_10 ∧ PrimePadicValIntCondition ∧ PrimeCondition_7 :=
  primeCondition_13 subEqAddNeg_3 hsubDepth
    hzeroWeierstrassCurve primePadicValuation

theorem corollariesInProof_118 (hA : LogConditionCondition_6)
    (argumentInProof_21 : LogConditionCondition_4) : CorollariesCondition_223 :=
  argumentInProof_21 powIdentityAddIdentity.1 oneNeZeroXRep gcdGcdDvdLeft hA

theorem hpropHdet_2 (hA : LogConditionCondition_6) (hU : LogConditionCondition_7)
    (hP : XRepConditionCorollariesCondition) : InjectiveXRepCondition corollariesInProof_57 :=
  hP powIdentityAddIdentity.1 oneNeZeroXRep gcdGcdDvdLeft (hU hA gcdGcdDvdLeft)
    (primePadicValInt gcdGcdDvdLeft) (hpropHdet castRingHomMvPolynomial_2)
    powDivisibilityPowLePowRight gcdDvdLeftGcdDvdRight

theorem hpropHdetPrimeCondition (hA : LogConditionCondition_6) (argumentInProof_21 : LogConditionCondition_4)
    (hU : LogConditionCondition_7) (hP : XRepConditionCorollariesCondition) (hS : CorollariesCondition_51)
    (hL : RangeFactorialCondition) (boundsInProof : NaiveHeightCardCondition) (argumentInProof_4 : CorollariesCondition_68)
    (hE : RangeFactorialCondition_2) : CorollariesCondition_40 := fun K hK ↦
  hE K (hL K powIdentityAddIdentity.2.1 (hpropHdet_2 hA hU hP)
      primeCondition_14.2.1 primeCondition_14.2.2 (hS K hK))
    (argumentInProof_4 (corollariesInProof_118 hA argumentInProof_21) powIdentityAddIdentity.2.1 boundsInProof)

theorem corollariesInProof_495 (hA : LogConditionCondition_6) (argumentInProof_21 : LogConditionCondition_4)
    (hU : LogConditionCondition_7) (hP : XRepConditionCorollariesCondition) (hS : CorollariesCondition_51)
    (hL : RangeFactorialCondition) (boundsInProof : NaiveHeightCardCondition) (argumentInProof_4 : CorollariesCondition_68)
    (hE : RangeFactorialCondition_2) (hD : CorollariesCondition_234) : CorollariesCondition_197 :=
  fun K hK ↦ hD _ (hpropHdetPrimeCondition hA argumentInProof_21 hU hP hS hL boundsInProof argumentInProof_4 hE K hK)

theorem pushNotCorollaries (hA : LogConditionCondition_6) (argumentInProof_21 : LogConditionCondition_4)
    (hU : LogConditionCondition_7) (hP : XRepConditionCorollariesCondition) (hS : CorollariesCondition_51)
    (boundsInProof : NaiveHeightCardCondition) (hT : MaxFactorialCondition_3)
    (hR : CorollariesCondition_231) : MaxFactorialCondition_2 := fun K hK ↦
  hR _ corollariesInProof_126 pushNotInProof_7
    (hT K powIdentityAddIdentity.2.2.2 (corollariesInProof_118 hA argumentInProof_21)
      (hpropHdet_2 hA hU hP) primeCondition_14.1 primeCondition_14.2.1
      primeCondition_14.2.2 (hS K hK) boundsInProof)

theorem corollariesInProof_237 (hA : LogConditionCondition_6) (argumentInProof_21 : LogConditionCondition_4)
    (hU : LogConditionCondition_7) (hP : XRepConditionCorollariesCondition) (hS : CorollariesCondition_51)
    (boundsInProof : NaiveHeightCardCondition) (hT : MaxFactorialCondition_3)
    (hR : CorollariesCondition_231) (hC : XRepConditionCondition_2) :
    MaxFactorialCondition := fun K hK ↦
  hC _ oneNeZeroXRep (pushNotCorollaries hA argumentInProof_21 hU hP hS boundsInProof hT hR K hK)

theorem maxFactorialCorollaries (hA : LogConditionCondition_6) (argumentInProof_21 : LogConditionCondition_4)
    (hU : LogConditionCondition_7) (hP : XRepConditionCorollariesCondition) (hS : CorollariesCondition_51)
    (hL : RangeFactorialCondition) (boundsInProof : NaiveHeightCardCondition) (argumentInProof_4 : CorollariesCondition_68)
    (hE : RangeFactorialCondition_2) (hT : MaxFactorialCondition_3)
    (hR : CorollariesCondition_231) (hC : XRepConditionCondition_2)
    (hI : MaxCondition_32) : MaxConditionCondition_7 := fun K c hK hc ↦
  hI c (maxRangeFactorial K) (maxFactorial_2 K) hc
    (hpropHdetPrimeCondition hA argumentInProof_21 hU hP hS hL boundsInProof argumentInProof_4 hE K hK)
    (corollariesInProof_118 hA argumentInProof_21) powIdentityAddIdentity.2.2.1 powIdentityAddIdentity.2.1
    (corollariesInProof_237 hA argumentInProof_21 hU hP hS boundsInProof hT hR hC K hK)

theorem corollariesInProof_486 (hA : LogConditionCondition_6) (argumentInProof_21 : LogConditionCondition_4)
    (hU : LogConditionCondition_7) (hP : XRepConditionCorollariesCondition) (hS : CorollariesCondition_51)
    (hL : RangeFactorialCondition) (boundsInProof : NaiveHeightCardCondition) (argumentInProof_4 : CorollariesCondition_68)
    (hE : RangeFactorialCondition_2) (hSM : LogCondition_29)
    (hMin : LogCondition_27) : CorollariesCondition_260 := fun K hK ↦
  hMin _ (hpropHdetPrimeCondition hA argumentInProof_21 hU hP hS hL boundsInProof argumentInProof_4 hE K hK)
    (hSM cRelationKey addEquivOfBijective_2) powIdentityAddIdentity
    totalWeightLog

end Corollaries
