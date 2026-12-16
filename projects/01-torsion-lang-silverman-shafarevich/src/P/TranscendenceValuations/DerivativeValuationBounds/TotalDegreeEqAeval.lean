import P.TranscendenceValuations.DerivativeValuationBounds.RelativeInequalityAt
import P.TranscendenceValuations.DerivativeValuationBounds.LinearMapIff
import P.TranscendenceValuations.DerivativeValuationBounds.PolynomialIdentity
set_option autoImplicit false

namespace UniformBounds.UnreachableTacticUnusedTacticTheory
open UniformBoundedness.ReductionModP.J

theorem totalDegreeEqAeval (factorialBound : UniformBounds.NumberFieldFinrankCondition_2) : UniformBounds.MvPolynomialAnalyticOnNhdCondition := by
  intro K L _ _ _ _ t tr top gt
  obtain ⟨D, du⟩ := derivationIdentity_6 (isTranscendenceBasisGtT tr top)
  obtain ⟨m, m0, g, g0Impl, h⟩ := (factorialBound K L gt.1 Unit _ D ⟨gt.1, isTranscendenceBasisGtT tr top, du⟩ Unit fun _ => t).1 gt
  refine mvPolynomialDistinct_6 tr top (D ()) ((du () ()).trans (if_pos rfl)) m0 g0Impl fun O natDegreeBound o => ?_
  obtain ⟨u, hu, b⟩ := h O ⟨natDegreeBound, o⟩
  refine ⟨u (), hu (), b.trans ?_⟩
  rw [evalInProof, Matrix.det_unique]
  exact mul_le_of_le_one_left' (inv_le_one_of_one_le₀ (le_max_left _ _))

end UniformBounds.UnreachableTacticUnusedTacticTheory
