import P.TranscendenceValuations.ReductionModPrimes.DualSep
import P.TranscendenceValuations.CartierOperators.MvPolynomialPolynomial
set_option autoImplicit false

namespace UniformBoundedness.ReductionModP
theorem fin : MvPolynomialEvalCondition_4 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ S h => h.den.elim fun e ⟨Δ, m, z, b⟩ => idealMvPowerSeries.fullEqMul S h e Δ m z b
end UniformBoundedness.ReductionModP
