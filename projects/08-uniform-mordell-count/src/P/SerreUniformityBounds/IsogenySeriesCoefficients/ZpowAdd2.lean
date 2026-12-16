module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.FactorialFactorialPos
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.ZpowAdd
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.HNsubHHmono
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.DerivativeIdentityCoeffIdentity

@[expose] public section

namespace Corollaries

theorem zpowAdd : PolynomialNatDegreeCondition_12 :=
  factorialFactorialPos_2 derivativeIdentityCoeffIdentity zpowAdd_2
    (hNsubHHmono zpowAdd_2)

end Corollaries
