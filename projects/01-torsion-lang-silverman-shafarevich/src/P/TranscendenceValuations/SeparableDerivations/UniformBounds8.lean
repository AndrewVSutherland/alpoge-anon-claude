import P.TranscendenceValuations.SeparableDerivations.PsiIsTranscendenceBasis
import P.TranscendenceValuations.ComputableDegreeBounds.IsIntegralGenBasis
set_option autoImplicit false

namespace UniformBounds.UnreachableTacticUnusedTacticTheory

theorem uniformBounds_59 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (natDegreeBound : UniformBounds.UpdateSubringCondition) (eta : UniformBounds.ValuationSubringPolynomialCondition) : UniformBounds.RangeAdjoinCondition_3 := fun N B m =>
  ⟨_, fun _ _ _ _ _ _ _ _ _ _ _ _ f ξ => powMemSpan_2 vEqZero natDegreeBound f eta (N := N) (B := B) (m := m) (a := 2 * N * m) rfl rfl ξ⟩

end UniformBounds.UnreachableTacticUnusedTacticTheory
