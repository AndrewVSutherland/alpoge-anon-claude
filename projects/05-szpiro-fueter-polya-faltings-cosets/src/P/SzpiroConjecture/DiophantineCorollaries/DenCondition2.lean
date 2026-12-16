module
public import P.SzpiroConjecture.DiophantineCorollaries.CorollariesCondition
public import P.SzpiroConjecture.CanonicalHeightBounds.Corollaries2
public import P.SzpiroConjecture.DiophantineCorollaries.DenCondition
public import P.SzpiroConjecture.DiophantineCorollaries.ElimPosHprod
public import P.SzpiroConjecture.DiophantineCorollaries.WeierstrassCurveToAffine
public import P.SzpiroConjecture.DiophantineCorollaries.Corollaries

@[expose] public section

namespace Corollaries

theorem corollariesInProof_190 (hA : LogConditionCondition_6) (argumentInProof_21 : LogConditionCondition_4)
    (hU : LogConditionCondition_7) (hP : XRepConditionCorollariesCondition) (hS : CorollariesCondition_51)
    (hL : RangeFactorialCondition) (boundsInProof : NaiveHeightCardCondition) (argumentInProof_4 : CorollariesCondition_68)
    (hE : RangeFactorialCondition_2)
    (hI : CorollariesMaxConditionCondition) : MaxConditionCorollariesCondition := fun K c hK hc ↦
  hI c (maxRangeFactorial K) powIdentityAddIdentity (corollariesInProof_118 hA argumentInProof_21)
    (hpropHdetPrimeCondition hA argumentInProof_21 hU hP hS hL boundsInProof argumentInProof_4 hE K hK) hc

theorem corollariesInProof_232 (hA : LogConditionCondition_6) (argumentInProof_21 : LogConditionCondition_4)
    (hU : LogConditionCondition_7) (hP : XRepConditionCorollariesCondition) (hS : CorollariesCondition_51)
    (hL : RangeFactorialCondition) (boundsInProof : NaiveHeightCardCondition) (argumentInProof_4 : CorollariesCondition_68)
    (hE : RangeFactorialCondition_2)
    (hR : CorollariesCondition_224) (hI : CorollariesCondition_110) :
    CorollariesCondition_225 := fun K c hK hc ↦
  hI c (maxRangeFactorial K) powIdentityAddIdentity (corollariesInProof_118 hA argumentInProof_21) (hR c hc)
    (hpropHdetPrimeCondition hA argumentInProof_21 hU hP hS hL boundsInProof argumentInProof_4 hE K hK)

theorem denCondition_2 (hA : LogConditionCondition_6) (argumentInProof_21 : LogConditionCondition_4)
    (hU : LogConditionCondition_7) (hP : XRepConditionCorollariesCondition) (hS : CorollariesCondition_51)
    (hL : RangeFactorialCondition) (boundsInProof : NaiveHeightCardCondition) (argumentInProof_4 : CorollariesCondition_68)
    (hE : RangeFactorialCondition_2)
    (hR : DenConditionCondition) (hI : CorollariesCondition_237) :
    CorollariesCondition_211 := fun K E hK hM ↦
  hI (maxRangeFactorial K) E powIdentityAddIdentity (corollariesInProof_118 hA argumentInProof_21)
    (hR E denCondition hM)
    (elimPosHprod weierstrassCurveToAffine_5 denCondition) corollariesInProof_299
    (hpropHdetPrimeCondition hA argumentInProof_21 hU hP hS hL boundsInProof argumentInProof_4 hE K hK)

end Corollaries
