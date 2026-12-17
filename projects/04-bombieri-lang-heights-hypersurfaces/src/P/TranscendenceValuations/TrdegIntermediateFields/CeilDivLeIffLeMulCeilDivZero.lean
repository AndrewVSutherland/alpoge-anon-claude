import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.TrdegIntermediateFields.TransitionMap2
import P.TranscendenceValuations.TrdegIntermediateFields.CenterInvariant3
set_option autoImplicit false

namespace UniformPoints.CeilDivLeIffLeMulIsDiscreteTheory.C
open UniformBounds

theorem hcnImpl (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (valuationIff : UniformBounds.RelativeInequalityAtValuation) (uniformBounds : UniformBounds.UpdateSubringCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (uniformPoints_9 : UniformPoints.C.SubmoduleSubalgebraCondition_2) : UniformPoints.C.AlgebraMapMatrixCondition := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E f _ F w finsuppStrictBound
  have submoduleInProof_2 : ∀ O : ValuationSubring M, KillKillData k O → (∀ a, algebraMap K M a ∈ O) ∨ IsDiscreteValuationRing (O.comap (algebraMap K M)) := fun O d =>
    have _ := d.1
    UniformBounds.topInProof_67.sumMemSubmodule_2 (algebraMap K M) O
  refine ⟨fun g h O d n ϖ p => ?_, fun ι κ _ b g m m0 b0Impl _ hg O d j o => ?_⟩
  · have e : w ⌈/⌉ w = 1 := le_antisymm ((ceilDiv_le_iff_le_mul finsuppStrictBound).2 (mul_one w).ge) (Nat.pos_of_ne_zero fun t => finsuppStrictBound.not_ge ((ceilDiv_le_iff_le_mul finsuppStrictBound).1 t.le))
    show BoundedByJacobianPower E O w (_ * ϖ ^ (w - w ⌈/⌉ w)) 1
    rw [e]
    exact ((centerInvariant f F vEqZero valuationIff uniformBounds uniformBounds_2 d (submoduleInProof_2 O d) finsuppStrictBound finsuppStrictBound (h _)).1 ϖ p).2 n
  · obtain ⟨a, c⟩ := centerInvariant f F vEqZero valuationIff uniformBounds uniformBounds_2 d (submoduleInProof_2 O d) m0 (μ := UniformPoints.C.submoduleInProof_8 D w b (O.comap (algebraMap K M))) (lt_max_of_lt_left one_pos)
      ((((uniformPoints_9 k K f.fg σ z D f).1 _ m).1 _).1 (hg j) _)
    refine ⟨fun ϖ p => ?_, c ι b w finsuppStrictBound b0Impl (fun r tendstoGtAtTop h => max_le tendstoGtAtTop (Nat.sInf_le ⟨tendstoGtAtTop, h⟩)) o⟩
    show BoundedByJacobianPower E O m (_ * ϖ ^ (m - m ⌈/⌉ 0)) 1
    rw [ceilDiv_zero]
    exact (a ϖ p).1
end UniformPoints.CeilDivLeIffLeMulIsDiscreteTheory.C
