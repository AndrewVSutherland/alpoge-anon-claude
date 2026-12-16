import P.TranscendenceValuations.ValuationHeightBounds.OverAlgebraicClosure
import P.TranscendenceValuations.ValuationHeightBounds.AevalEquivCompAevalApply
set_option autoImplicit false

namespace UniformPoints.ExistsIdealLeLiesOverOfLeAlgebraTheory
theorem uniformPoints_8 : UniformPoints.AlgebraicIndependentIsIntegral := by
  intro k _ _ _ K ι ν _ _ _ _ ξ a y X hy hi x hx
  by_cases h : ∀ i, ∑ j, a i j * x j = 0
  · exact ⟨x, hx, h, .inl rfl⟩
  obtain ⟨i, p0⟩ := not_forall.1 h
  obtain ⟨E, _, _, isUnitComap, α, v, w, s, q, hvImpl, hw, hs⟩ := aevalEqAlgebraMap hy hi (fun P z => hx z) p0
  exact ⟨s, fun P z => val hw P (q P z), hs, .inr ⟨E, _, _, isUnitComap, α, v, w, hvImpl, hw, fun _ _ u P z => val u P (q P z)⟩⟩
end UniformPoints.ExistsIdealLeLiesOverOfLeAlgebraTheory
