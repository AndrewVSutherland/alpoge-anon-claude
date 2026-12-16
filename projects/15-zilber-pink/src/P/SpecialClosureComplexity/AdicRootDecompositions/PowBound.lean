import P.SpecialClosureComplexity.AdicRootDecompositions.SubringCondition
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix
open L (MvPolynomialIsHomogeneousCondition)
section gen
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] {v : Val K}
end gen
section memUnitsIff_4
variable {l : ℕ} [Fact l.Prime]
end memUnitsIff_4
section oneLtLog
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
  (d : subInProof_13 L l c a β B δ w t)
end oneLtLog
section memUnitsIff_2
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
  (d : subInProof_13 L l c a β B δ w t)
end memUnitsIff_2
section memUnitsIff
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
  (d : subInProof_13 L l c a β B δ w t)
end memUnitsIff
section memUnitsIff_3
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
  (d : subInProof_13 L l c a β B δ w t)
end memUnitsIff_3
theorem powBoundInProof_807 [PureShimuraBounds.T.Sc] (hG : PureShimura.AdicIndexBounds.T.FinrankValuationConditionCondition) : PureShimura.AdicIndexBounds.T.MvPolynomialSubgroupCondition := by
  intro c
  obtain ⟨RangeStepCondition_2, inclInProof_2⟩ := hG c
  refine ⟨0, fun C _ => ⟨2 * RangeStepCondition_2 + 3, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hg : SubringAdjoinCondition L l β RangeStepCondition_2 c := inclInProof_2 n L ℚ_[l] (subIffIdeal l) _ d.ok.1
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := powBoundInProof_255 β
  have e1 : (l : ℝ) ^ (4 * a + (2 * RangeStepCondition_2 + 3) * β) = ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * RangeStepCondition_2 + 3) := by
    rw [pow_add, pow_mul', pow_mul']
  have e2 : (l : ℝ) ^ ((2 * RangeStepCondition_2 + 3) * β) = ((l : ℝ) ^ β) ^ (2 * RangeStepCondition_2 + 3) := by rw [pow_mul']
  intro k hk
  refine ⟨fun k' hk' κ hκ => ?_, fun y hy hb => ?_⟩
  · try intro g
    obtain ⟨h1, h2, h3⟩ := matrixSubring_13 d hg hk hk' hκ
    refine ⟨by rw [e1]; exact h1, by rw [e2]; exact matrixInProof_382 h2 (pow_le_pow_right₀ hb1 (by omega)),
      fun y hy hy1 => ?_⟩
    obtain ⟨y', hy', h⟩ := h3 y hy hy1
    refine ⟨y', hy', subringInProof_197 h ?_⟩
    rw [e2]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hb1 (by omega)) (by positivity)
  · rw [e2]; exact subringInProof_197 (subringInProof_272 d hg hk y hy hb) (le_self_pow₀ hb1 (by omega))
end PureShimura.AdicIndexBounds
