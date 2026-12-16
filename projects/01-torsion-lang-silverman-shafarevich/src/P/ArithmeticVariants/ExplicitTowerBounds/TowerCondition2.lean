import P.EffectiveVojtaInequality.VojtaBoundAssembly.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.AbcStatements.Tower

namespace Arithmetic.PointsImpl
open AbcStatement (tower)
open AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl

def TowerCondition_7 : Prop := (AbcStatementPairCondition fun g => tower 3 (10 ^ 23 * (g + 1) ^ 60)) ∧
  (MvPolynomialIsHomogeneousCondition_11 fun g => tower 3 (10 ^ 26 * (g + 1) ^ 30)) ∧ NumberFieldExceptionalCondition fun g => tower 3 (10 ^ 26 * (g + 1) ^ 30)

end Arithmetic.PointsImpl
