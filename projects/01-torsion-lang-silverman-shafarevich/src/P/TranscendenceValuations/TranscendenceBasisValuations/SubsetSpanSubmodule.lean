import P.TranscendenceValuations.TranscendenceBasisValuations.IsLocalHomAdjoin
import P.TranscendenceValuations.TranscendenceBasisValuations.PowNeMvPolynomial

set_option autoImplicit false
namespace UniformBounds.ToRatAlgebraDivisionRingTheory
theorem key0Impl : UniformBounds.PderivDivisibilityAevalIdentity := by
  intro Ω R _ _ _ _ _ κ _ _ y D h M x l J w d hd d0
  exact powNeMvPolynomial w h.tb (aevalIdentity_2 Ω x) (fun b => Submodule.subset_span ⟨J b, rfl⟩) hd d0
end UniformBounds.ToRatAlgebraDivisionRingTheory
