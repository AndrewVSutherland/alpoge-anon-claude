module
public import P.SzpiroConjecture.ModularParametrization.LogHcardCard
public import P.SzpiroConjecture.LSeriesBounds.LogEqOfPowLeOfLtPowHC
public import P.SzpiroConjecture.ModularParametrization.PiGtThreeLog
public import P.SzpiroConjecture.LSeriesBounds.BaseChangeLFunction2
public import P.SzpiroConjecture.LSeriesBounds.MulNonnegRpowNonneg
public import P.SzpiroConjecture.LSeriesBounds.CastRingHomWeierstrassCurve
public import P.SzpiroConjecture.LSeriesBounds.LogLogNonneg
public import P.SzpiroConjecture.ModularParametrization.CastNonnegIcoIci
public import P.SzpiroConjecture.LSeriesBounds.CastNonnegInlInr
public import P.SzpiroConjecture.LSeriesBounds.HcentHconv
public import P.SzpiroConjecture.LSeriesBounds.BaseChangeLFunction

@[expose] public section

namespace Corollaries

theorem corollariesInProof_348 : WeierstrassCurvePeriodPairCondition_9 := baseChangeLFunction_2 logInProof_91 piGtThreeLog

theorem corollariesInProof_462 : CuspFormExpCondition := castNonnegIcoIci piGtThreeLog

theorem corollariesInProof_328 : NaturalInequalityAtWeierstrass_6 := castRingHomWeierstrassCurve corollariesInProof_348 mulNonnegRpowNonneg

theorem hcentHconvCorollaries : NaturalInequalityAtPrimeCondition := hcentHconv logLogNonneg_5 corollariesInProof_462 castNonnegInlInr

theorem corollariesInProof_360 : NaturalInequalityAtWeierstrass_2 :=
  baseChangeLFunction_3 logLogNonneg_5 corollariesInProof_462 castNonnegInlInr

theorem corollariesInProof_443 :
    InjectiveCountableCondition_3 ∧ WeierstrassCurvePeriodPairCondition_11 ∧ CuspFormLogCondition ∧ WeierstrassCurvePeriodPairCondition_9 ∧ NaturalInequalityAtWeierstrass ∧ NaturalInequalityAtWeierstrass_6 ∧ CuspFormIteratedDerivCondition ∧
      CuspFormExpCondition ∧ DifferentiableExpCondition_6 ∧ NaturalInequalityAtPrimeCondition ∧ NaturalInequalityAtWeierstrass_2 :=
  ⟨logHcardCard, logInProof_91, piGtThreeLog, corollariesInProof_348, mulNonnegRpowNonneg,
    corollariesInProof_328, logLogNonneg_5, corollariesInProof_462, castNonnegInlInr, hcentHconvCorollaries,
    corollariesInProof_360⟩

end Corollaries
