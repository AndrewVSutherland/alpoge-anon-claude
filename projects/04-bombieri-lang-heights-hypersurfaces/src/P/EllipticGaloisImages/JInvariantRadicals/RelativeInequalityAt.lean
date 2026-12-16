module
public import P.EllipticGaloisImages.JInvariantRadicals.HpHcongCardCondition
public import P.EllipticGaloisImages.FrobeniusAtPrimes.FactorialPrimeJInv
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.RelativeInequalityAtMaxLogCondition
public import P.EllipticGaloisImages.JInvariantRadicals.HclosureHp

@[expose] public section

namespace Corollaries

open AbcStatement

theorem modularFormInProof_13 : NumberFieldWeierstrassCurveCondition_12 ∧ NumberFieldWeierstrassCurveCondition_8 :=
  factorialPrimeJInv cardCondition_25 mapSubMaxLe outInProof_2
    traceBoundOut rangeCardPos univFilterModularForm
    modularFormInProof_7 modularFormInProof_4 cardCondition_4.2.2.2.2.2.1
    zModCard cardCondition_2.1 cardCondition_2.2.1 cardCondition_2.2.2.2.1 cardCondition_4.2.1
    cardCondition_4.2.2.1 cardCondition_4.2.2.2.1 cardCondition_4.2.2.2.2.1 cardConditionModularForm
    posHA hnormHouseIdentity corollariesInProof_90 hevenLatticeHsurjLattice
    cardCondition_46

theorem permMulAut : RealCondition :=
  cardCondition_46

theorem modularFormInProof_11 : NumberFieldWeierstrassCurveCondition_12 :=
  modularFormInProof_13.1

theorem modularFormInProof_19 : NumberFieldWeierstrassCurveCondition_8 :=
  modularFormInProof_13.2

theorem modularFormInProof_8 : NumberFieldWeierstrassCurveCondition_11 :=
  hpCeilPos (logDivNonneg logBound_180)
    primeHdiagPosHA modularFormInProof_11

theorem hclosureHpModularForm : NumberFieldWeierstrassCurveCondition_24 :=
  hclosureHp modularFormInProof_8 modularFormInProof_19
    posHACardCondition (logDivNonneg_2 corollariesInProof_124)
    cardCondition_31 himageImage

theorem relativeInequalityAt_33 : NumberFieldWeierstrassCurveCondition_13 → ∀ A : ℕ → ℕ, (∀ d, RelativeInequalityAt d (1 / 100) (A d)) →
    NumberFieldWeierstrassCurveCondition_4 (maxLog_2 A) ∧ WeierstrassCurvePrimeCondition_3 (maxLog_2 A 1 1) :=
  keyNumberField_3 modularFormInProof_8

end Corollaries
