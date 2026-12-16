module
public import P.ThetaNullHeights.SymmetricForms.FactsHprod
public import P.ThetaNullHeights.SymmetricForms.MvPolynomial
public import P.ThetaNullHeights.SymmetricForms.Chart

@[expose] public section

namespace Arithmetic.AbelianHeights.ThetaNullHeight

public theorem factsHprodMvPolynomial : LiftBelowConditionCondition :=
  LiftBelowConditionCondition.factsHprod LiftBelowConditionCondition.mvPolynomialInProof_193 LiftBelowConditionCondition.unfoldArithmetic_3

end Arithmetic.AbelianHeights.ThetaNullHeight
