module
public import P.ThetaIntegralModels.UniformCechExactness.ArithmeticAbelianHeightsCondition

public section

namespace Arithmetic.AbelianHeights.UniformCechExactness

open RankTwistDiffVertexData

theorem matrixMulVecSum : LinearOrderRankCondition := by
  intro ι B _ _ C j
  refine ⟨fun c => ?_, fun c => ?_, fun c c' => ?_⟩
  · funext J
    simp only [rankInProof_2, filterCard_2, Matrix.mulVec_sum, Matrix.mulVec_smul]
  · funext J
    rw [rankInProof_2, rankInProof_2, Matrix.mulVec_mulVec, ← Matrix.map_mul, C.diff_mul_diff,
      Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec]
    rfl
  · funext J
    simp only [rankInProof_2, Pi.add_apply, Matrix.mulVec_add]

end Arithmetic.AbelianHeights.UniformCechExactness
