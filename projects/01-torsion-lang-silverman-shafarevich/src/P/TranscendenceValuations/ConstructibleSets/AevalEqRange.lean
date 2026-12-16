import P.TranscendenceValuations.ConstructibleSets.UnpairAtTop
import P.TranscendenceValuations.ConstructibleSets.FinSuccEquivQuotient
set_option autoImplicit false
namespace EffectiveDefinability.IsIntegrallyClosedDvdIffIsMaximalTheory
theorem aevalEqRange : EffectiveDefinability.SubringContainsSpecialLinear := fun _ _ _ _ h _ n =>
  haveI := h.1
  sMemEval h.2 fun a => n fun G m => a G m
end EffectiveDefinability.IsIntegrallyClosedDvdIffIsMaximalTheory
