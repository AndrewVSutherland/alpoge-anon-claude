import P.NumberFieldHouses.EffectiveCurveHeights.ArithmeticCondition
import P.NumberFieldHouses.EffectiveCurveHeights.NormIdentity

namespace Arithmetic.D
open Polynomial

theorem normIdentityMvPolynomial : MvPolynomialMonicCondition_3 := by
  intro R S _ _ φ G H hG
  exact normIdentity_4 (MvPolynomial.map φ) hG H

end Arithmetic.D
