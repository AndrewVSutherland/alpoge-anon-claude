import P.TranscendenceValuations.ReductionModPrimes.ValuationOver
import P.TranscendenceValuations.ReductionModPrimes.DualSep
set_option autoImplicit false

namespace UniformBoundedness.RelativeReductionModP
theorem finValuation (k : Type) [Field k] [CharZero k] : FrameValuationCondition k := fun _ _ _ _ _ _ O _ z _ _ f d =>
  have := f.fin
  (ReductionModP.J.evalStrictBound (ReductionModP.matrixGtEval k) O.valuation f.dual f.ind (fun c => (O.valuation_le_one_iff _).2 (d.1 c)) d.2.1 d.2.2 z).imp_right
    fun h m => h fun j => (O.valuation_le_one_iff _).2 (m j)
end UniformBoundedness.RelativeReductionModP
