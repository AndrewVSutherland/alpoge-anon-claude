import P.TranscendenceValuations.CurveOrbitPoints.MulSingleBijective
import P.TranscendenceValuations.CurveOrbitPoints.BindXRight
set_option autoImplicit false

theorem ProjectiveDynamics.CurveOrbitUltraproduct.isTranscendenceBasisIs : ProjectiveDynamics.CurveOrbitUltraproduct.PullCondition_4 := ProjectiveDynamics.submoduleBinaryPolynomial.pow fun _ _ _ _ _ _ h => h.fderivIdentity
