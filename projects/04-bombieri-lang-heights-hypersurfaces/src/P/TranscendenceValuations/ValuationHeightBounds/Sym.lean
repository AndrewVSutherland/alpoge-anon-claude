import P.TranscendenceValuations.ValuationHeightBounds.OverAlgebraicClosure
import P.TranscendenceValuations.ValuationHeightBounds.OneEqMkDvdIffIsRoot
set_option autoImplicit false

namespace UniformPoints.OptOneEqMkTheory
theorem sym : UniformPoints.SubmoduleMvPolynomialCondition_2 := by
  intro k E _ _ _ _ _ _ ψ hψ ν _ α α0
  obtain ⟨P, h⟩ := rangeEqIdeal hψ α0
  refine ⟨(MvPolynomial.optionEquivLeft k ν).symm P, fun c => ?_⟩
  obtain ⟨v, t, a, b⟩ := h c
  exact ⟨v, t, (opt c P).trans a, b⟩
end UniformPoints.OptOneEqMkTheory
