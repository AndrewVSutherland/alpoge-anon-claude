import P.TranscendenceValuations.ValuationIntegrality.OverValuation
import P.TranscendenceValuations.ValuationIntegrality.Tangent
set_option autoImplicit false

namespace UniformPoints.IsTranscendenceBasisNotGeTheory
theorem contDiffAtInProof_2 : UniformPoints.SmoothAdjoinCondition := fun _ _ _ _ _ _ _ _ _ _ z _ f _ _ ξ top smImpl q hq =>
  have := smImpl.formallySmooth
  tangentImpl ξ top z f.tb q fun _ m => hq m
end UniformPoints.IsTranscendenceBasisNotGeTheory
