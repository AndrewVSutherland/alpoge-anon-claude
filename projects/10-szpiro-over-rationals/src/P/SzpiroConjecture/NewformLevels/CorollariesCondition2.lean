module
public import P.SzpiroConjecture.NewformLevels.AbcStatementNaturalInequalityAt
public import P.SzpiroConjecture.NewformLevels.CorollariesCondition

@[expose] public section

namespace Corollaries

def CorollariesCondition_479 : Prop :=
  NaturalInequalityAtWeierstrass_2 → CuspFormPrimeConditionCondition → WeierstrassCurvePrimeCondition_2 → CuspFormMellinConvergentCondition → WeierstrassCurveIsGloballyMinimal →
    AbcStatementNaturalInequalityAt_2

def CorollariesCondition_363 : Prop := RelativeInequalityAtNumberField_3 → AbcStatementNaturalInequalityAt

def CorollariesCondition_408 : Prop :=
  CuspFormIteratedDerivCondition → CuspFormExpCondition → DifferentiableExpCondition_6 → NaturalInequalityAtWeierstrass → WeierstrassCurveMaxCondition → WeierstrassCurvePeriodPairCondition_3 →
    CuspFormPrimeConditionCondition → WeierstrassCurvePrimeCondition_2 → CuspFormMellinConvergentCondition → WeierstrassCurveIsGloballyMinimal → WeierstrassCurveCondition →
      AbcStatementNaturalInequalityAt_3

def CorollariesCondition_325 : Prop := TendstoNaiveHeightCondition → PrimeConditionIsOfFinAddOrder_4

def CorollariesCondition_405 : Prop :=
  NaturalInequalityAtCondition_2 → CorollariesCondition_15 → WeierstrassCurveIsGloballyMinimal_2 → CorollariesCondition_19 → AbcStatementNaturalInequalityAt_4

end Corollaries
