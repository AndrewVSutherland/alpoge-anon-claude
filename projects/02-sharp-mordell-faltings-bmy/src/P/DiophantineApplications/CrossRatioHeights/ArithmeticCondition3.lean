module
public import P.DiophantineApplications.CrossRatioHeights.ArithmeticCondition4
public import P.DiophantineApplications.CrossRatioHeights.ArithmeticCondition5

@[expose] public section

noncomputable section

namespace Arithmetic.MvPolynomialIsHomogeneousCondition_7

open AbcStatement Arithmetic.PreperiodicPoints IsDedekindDomain NumberField Real Module Height

def ArithmeticCondition_509 : Prop :=
  MvPolynomialIsHomogeneousCondition_55 → MvPolynomialIsHomogeneousCondition_34 → NumberFieldFinrankCondition_96 → NumberFieldFinrankCondition_181 → NumberFieldInjectiveCondition_6 → NumberFieldLogCondition_21 →
    MvPolynomialIsWeightedHomogeneous_5

def ArithmeticCondition_447 : Prop := MvPolynomialIsWeightedHomogeneous_5 → MvPolynomialIsWeightedHomogeneous_7

end Arithmetic.MvPolynomialIsHomogeneousCondition_7
