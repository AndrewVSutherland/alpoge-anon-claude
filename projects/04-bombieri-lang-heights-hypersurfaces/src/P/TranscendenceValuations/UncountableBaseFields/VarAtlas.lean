import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.UncountableBaseFields.AckBoundSucc

set_option autoImplicit false
noncomputable section
namespace UniformPoints.OneLePowIsEmptyIffIsAlgebraicTheory.W
open UniformPoints.W

theorem varAtlas (uniformPoints_24 : UniformPoints.W.SubmoduleCondition_28) : UniformPoints.W.SubmoduleCondition_20 := by
  unfold UniformPoints.W.SubmoduleCondition_20 UniformPoints.W.submoduleInProof_53
  refine ⟨fun s => ackIterateSuccApply 6 (5 * s + 1) s, fun s => ?_, fun s n => ?_⟩
  · have hb : Bd 7 1 s (5 * s + 1) := Bd.sNeMass (by have := xBound_9 (k := 7) (j := 0) (x := s); nlinarith [Nat.mul_le_mul this this, Nat.le_mul_self s]) (by norm_num)
    exact (Bd.isHomogeneousEqMatrix (k := 6) le_rfl (Bd.subInProof_2 (a := s)) hb).mono (by norm_num)
  · by_cases e : n ≤ s
    · exact unfoldUniformBounds_2 (ackBoundSucc uniformPoints_24 n s) (ackMonoRightIterateLeOfLeLe le_rfl (by omega) le_rfl)
    · exact unfoldUniformBounds (by omega)

end UniformPoints.OneLePowIsEmptyIffIsAlgebraicTheory.W
