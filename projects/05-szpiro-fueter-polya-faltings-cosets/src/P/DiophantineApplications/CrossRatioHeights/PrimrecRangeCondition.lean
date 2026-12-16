module
public import P.DiophantineApplications.CrossRatioHeights.MvPolynomialNumberFieldCondition
public import P.DiophantineApplications.CrossRatioHeights.ArithmeticExplicitInequalities
public import P.DiophantineApplications.CrossRatioHeights.DepConditionLiouvilleCondition
public import P.DiophantineApplications.CrossRatioHeights.ArithmeticConditionCondition2
public import P.DiophantineApplications.CrossRatioHeights.ArithmeticCondition

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints.ExplicitInequalitiesImpl

open Arithmetic.PreperiodicPoints

def ArithmeticConditionCondition_97 : Prop :=
  ArithmeticCondition_136 → NumberFieldSizeConditionCondition → SubfieldLiftConditionCondition → CharZeroIntermediateFieldCondition_42 → CharZeroIntermediateFieldCondition_36 → NumberFieldIntermediateField_12 →
    NumberFieldFinrankCondition_199

def ArithmeticConditionCondition_106 : Prop := ArithmeticCondition_136 → NumberFieldSizeConditionCondition → NumberFieldSizeConditionCondition_2

def ArithmeticExplicitInequalities_18 : Prop :=
  NumberFieldIntermediateField_15 → CharZeroTranscendentalCondition_9 → NumberFieldIsIntegralCondition_4 → NumberFieldLogCondition_24 → NumberFieldFinrankCondition_186 arithmeticExplicitInequalities_9

def PrimrecCondition_3 : Prop := Primrec arithmeticExplicitInequalities_9

def PrimrecRangeCondition : Prop := ∀ B : ℕ → ℕ → ℕ, Primrec₂ B → Primrec₂ (rangeInProof_13 B)

end Arithmetic.PreperiodicPoints.ExplicitInequalitiesImpl
