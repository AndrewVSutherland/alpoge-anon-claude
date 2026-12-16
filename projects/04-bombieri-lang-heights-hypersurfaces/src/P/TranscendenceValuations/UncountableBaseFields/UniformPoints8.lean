import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.ComputableDegreeBounds.IsIntegralGenBasis
import P.TranscendenceValuations.ComputableDegreeBounds.ComapIdentity

set_option autoImplicit false
namespace UniformPoints.ComputableAdjoinTheory.W
open UniformPoints.W UniformPoints.ToRatAlgebraDivisionRingTheory
theorem comapIdentityLePow (s : ℕ) : comapIdentity s s s ≤ E (100 ^ 1) s := by
  unfold comapIdentity
  exact Bd.mono (j := 14) (.add (.mul (.add (.mul .subInProof_2 (.add (.add (.mul (.mul .subInProof_2 .subInProof_2) (.mul (.mul .ackBound .subInProof_2) .subInProof_2))
    (.mul (.succImpl (.mul (.mul .subInProof_2 (.mul .subInProof_2 (.add .subInProof_2 .subInProof_2))) .subInProof_2)) .subInProof_2)) (.mul .subInProof_2 .subInProof_2))) (.mul .subInProof_2 (.mul .subInProof_2 (.add .subInProof_2 .subInProof_2)))) .subInProof_2) (.mul (.succImpl .subInProof_2) .subInProof_2))
theorem uniformPoints_12 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (natDegreeBound : UniformBounds.UpdateSubringCondition) (eta : UniformBounds.ValuationSubringPolynomialCondition) : UniformPoints.W.LinearIndependentMatrixCondition := by
  refine ⟨fun s => comapIdentity s s s, comapIdentityLePow, fun σ N a m b => ?_⟩
  intro k K _ _ _ _ _ κ _ _ y D f ξ p q r
  obtain ⟨d, d0, h⟩ := UniformBounds.UnreachableTacticUnusedTacticTheory.powMemSpan_2 vEqZero natDegreeBound f eta (N := N) (B := σ) (m := m) (a := 2 * N * m) rfl rfl ξ p q r
  exact ⟨d, d0, fun g u => submoduleBound_32 _ a b (h g u)⟩
end UniformPoints.ComputableAdjoinTheory.W
