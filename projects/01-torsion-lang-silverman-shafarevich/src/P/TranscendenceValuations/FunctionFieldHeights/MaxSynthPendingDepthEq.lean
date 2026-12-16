import Mathlib
import P.TranscendenceValuations.FunctionFieldHeights.FullCondition
import P.TranscendenceValuations.FunctionFieldHeights.IdealMvPolynomialIsHomogeneousRat
import P.TranscendenceValuations.FunctionFieldHeights.MvPolynomialCoeffCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial FunctionFieldHeights
noncomputable section

theorem maxSynthPendingDepthEq (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (V : ValuationSubring AlgebraicClosureCarrier) : idealMvPolynomial_8 S V = idealMvPolynomial_37 V S.I := rfl

end
end ValuationHeightToolkit
