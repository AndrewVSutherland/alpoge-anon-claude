module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.Polynomial
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.CharZeroPowerSeries
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.ZpowAdd2

@[expose] public section

namespace Corollaries

theorem polynomialZpowAdd : PolynomialNatDegreeCondition_3 :=
  charZeroPowerSeries polynomialInProof_42 zpowAdd

end Corollaries
