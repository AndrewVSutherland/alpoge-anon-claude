import Mathlib
import P.TranscendenceValuations.ProjectiveLineMaps.BinaryPolynomial2
import P.TranscendenceValuations.ProjectiveLineMaps.EvalDistinct

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveLineDynamics

namespace C

theorem mvPolynomialEvalDistinct : ProjectiveLineDynamics.mvPolynomialInProof_2.evalDistinct_5 := by
  intro L _ m O₁ O₂ h1 h2
  exact ProjectiveLineDynamics.evalDistinct_5 h1 h2

end C

end ProjectiveLineDynamics
