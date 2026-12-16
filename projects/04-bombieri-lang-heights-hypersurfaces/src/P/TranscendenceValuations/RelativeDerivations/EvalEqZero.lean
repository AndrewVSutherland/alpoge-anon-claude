import P.TranscendenceValuations.RelativeDerivations.AddSubmonoidTotalDegreeCondition
import P.TranscendenceValuations.CurvePlaces.Hprod
set_option autoImplicit false
namespace UniformPoints.UnionSingletonRestrictScalarsTopTheory.V
theorem evalEqZero_8 (uniformPoints_15 : UniformPoints.AlgebraicIndependentAdjoinCondition) : UniformPoints.V.SubmoduleIsTranscendenceBasis := ⟨_, fun _ => valuationLePow rfl, fun _ _ _ _ _ _ _ _ _ _ _ ⟨n, hz, hs, _, top, _, toOverBaseChange, h⟩ hu ⟨_, castAddEqEval, h'⟩ =>
  let ⟨p, θ, χ, p0, d, t, ⟨g, g0Impl, a, b⟩, e⟩ := existsMvPolynomialPolynomial uniformPoints_15 n hz hs top toOverBaseChange (valuationIffMul.1 h).1 ((valuationIffMul.1 h).2 0) hu castAddEqEval (valuationIffMul.1 h').1 (valuationIffMul.1 h').2 rfl
  ⟨p, θ, χ, p0, d.trans (Nat.le_add_right _ _), t, ⟨g, g0Impl, valuationIffMul.2 ⟨a.mono (Nat.le_add_left _ _), fun i => (b i).mono (Nat.le_add_left _ _)⟩⟩, e⟩⟩
end UniformPoints.UnionSingletonRestrictScalarsTopTheory.V
