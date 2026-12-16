import P.TranscendenceValuations.ComputableDegreeBounds.PreIrreducible
import P.TranscendenceValuations.ComputableDegreeBounds.IsIntegralGenBasis
import P.TranscendenceValuations.ComputableDegreeBounds.ComapIdentity

set_option autoImplicit false
namespace UniformPoints.ToRatAlgebraDivisionRingTheory
theorem uniformPoints_12 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (natDegreeBound : UniformBounds.UpdateSubringCondition) (eta : UniformBounds.ValuationSubringPolynomialCondition) : UniformPoints.LinearIndependentMatrixCondition := by
  refine ⟨_, computableGtComapIdentity, fun σ N a m b => ?_⟩
  intro k K _ _ _ _ _ κ _ _ y D f ξ p q r
  obtain ⟨d, d0, h⟩ := UniformBounds.UnreachableTacticUnusedTacticTheory.powMemSpan_2 vEqZero natDegreeBound f eta (N := N) (B := σ) (m := m) (a := 2 * N * m) rfl rfl ξ p q r
  exact ⟨d, d0, fun g u => submoduleBound_32 _ a b (h g u)⟩
end UniformPoints.ToRatAlgebraDivisionRingTheory
