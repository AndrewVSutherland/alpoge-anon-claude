module

public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddNeTopNeTopOfLeNeTop
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.SumSumSumCommFlat

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry}

structure SubWordMatrixWordData (A : ArithmeticGaussianGeometry) (ι κ₁ κ₂ μ θ : Type) [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ]
    [Fintype θ] where
  S : A.M.Sub ι
  word : A.IsStepGenerated S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  r : ℝ
  bound : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r
  U : μ → A.M.Sub Unit
  steps : ∀ j, U j ∈ A.stepSubspaces
  T : A.M.Sub θ
  e : (κ₁ ⊕ κ₂) ⊕ μ ≃ ι ⊕ θ
  hElimIdentity : reindexSubspace e (directSumSubspace (directSumSubspace (firstProjection (rationalImage g S)) (flat (rationalImage g S))) (BinaryForms.piSubspace U)) = directSumSubspace S T

namespace SubWordMatrixWordData
variable {ι κ₁ κ₂ μ θ : Type} [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ] [Fintype θ]
  (c : SubWordMatrixWordData A ι κ₁ κ₂ μ θ)
def mvPolynomialInProof_4 : ℝ := A.globalImageDefect c.g c.S + A.globalImageDefect (projLeftMatrix κ₁ κ₂) (rationalImage c.g c.S) - FiniteMassSubmoduleSystem.rank c.S * c.r - logRowSupportCost c.g -
  ∑ j, Real.binEntropy (FiniteMassSubmoduleSystem.rank (c.U j))
theorem inlBound (q N : ℕ) {α s : ℝ} (h : A.SubSupportMonomialCondition (existsMatrixDiagonal N c.S) (α - c.r) s) :
    A.SubSupportMonomialCondition (existsMatrixDiagonal (N * (q + 1)) c.S) α
      ((α - c.r) * (N * FiniteMassSubmoduleSystem.rank c.S) + q * (s - N * ∑ j, Real.binEntropy (FiniteMassSubmoduleSystem.rank (c.U j))) +
        (q + 1) * N * (A.globalImageDefect c.g c.S + A.globalImageDefect (projLeftMatrix κ₁ κ₂) (rationalImage c.g c.S) - logRowSupportCost c.g)) := by
  have hw : A.IsStepGenerated (rationalImage c.g c.S) := subInProof_16 _ c.word
  have hmid := FinSubfieldOverData.binEntropyInProof_2 c.steps ⟨c.e, c.hElimIdentity⟩
    (by rw [FinSubfieldOverData.flatIdentity_3, FinSubfieldOverData.evalDistinctIdentity_2 c.inj]) N h
  rw [← FinSubfieldOverData.flatIdentity_6, ← FinSubfieldOverData.elimIdentity_29] at hmid
  have hs := FinSubfieldOverData.emptySubsemiringDep (FinSubfieldOverData.blockDiagonalApply N hw) hmid q
  rw [FinSubfieldOverData.matrixIdentity_360 N hw, ← (FinSubfieldOverData.subsemiringDep_12 N _).relIdentity_11, FinSubfieldOverData.mulIdentity_209,
    FinSubfieldOverData.evalDistinctIdentity_2 c.inj] at hs
  have hg := FinSubfieldOverData.logUniv_4 c.inj c.word c.bound (N * (q + 1))
    ((((FinSubfieldOverData.subsemiringDep_12 N _).symm.existsMatrixDiagonal (q + 1)).trans
      (FinSubfieldOverData.subsemiringDep_17 (q + 1) N _)).subsemiringDep_10 hs)
  refine hg.mono (le_of_eq ?_)
  push_cast
  ring

private theorem rangeIdentity_143 (L : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (L - 1) ^ j * L ^ (k + 1 - j) =
    (L - 1) * ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) + L ^ (k + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.add_sub_add_right]
    ring
  · simp

private theorem powLeRange_2 {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : L = 2 * k) :
    L ^ k * (k / 2) ≤ ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL0Impl : 0 < L := by rw [hL]; linarith
  have hp : 0 < L ^ k := pow_pos hL0Impl k
  calc L ^ k * (k / 2) = ∑ _j ∈ Finset.range k, L ^ k / 2 := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun j hjm => ?_
  have hjk := (Finset.mem_range.1 hjm).le
  have hj : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have hb := one_add_mul_le_pow (a := -1 / L) (by rw [le_div_iff₀ hL0Impl]; rw [hL]; linarith) j
  have he : (L - 1) ^ j * L ^ (k - j) = L ^ k * (1 + -1 / L) ^ j := by
    rw [show L ^ k = L ^ j * L ^ (k - j) by rw [← pow_add, Nat.add_sub_cancel' hjk],
      show (1 + -1 / L) = (L - 1) / L by field_simp; try ring, div_pow]
    field_simp
    try ring
  have hjL : (j : ℝ) * (-1 / L) ≥ -1 / 2 := by
    rw [ge_iff_le, mul_div_assoc', le_div_iff₀ hL0Impl]; rw [hL]; linarith
  rw [he]
  nlinarith

set_option linter.unusedVariables false in
theorem pairIdentity_3 (hc : 0 ≤ c.mvPolynomialInProof_4) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (α : ℝ) :
    A.SubSupportMonomialCondition (existsMatrixDiagonal (L ^ k) c.S) α (α * (L ^ k * FiniteMassSubmoduleSystem.rank c.S) +
      c.mvPolynomialInProof_4 * ∑ j ∈ Finset.range k, ((L : ℝ) - 1) ^ j * L ^ (k - j)) := by
  induction k generalizing α with
  | zero =>
    refine (SubSupportMonomialCondition.mulGt_3 (existsMatrixDiagonal (L ^ 0) c.S) α).mono (le_of_eq ?_)
    rw [FinSubfieldOverData.mulIdentity_209]
    simp
  | succ k ih =>
    have h := c.inlBound (L - 1) (L ^ k) (ih (α - c.r))
    rw [Nat.sub_add_cancel hL, ← pow_succ] at h
    refine h.mono ?_
    have hH : 0 ≤ ∑ j, Real.binEntropy (FiniteMassSubmoduleSystem.rank (c.U j)) :=
      Finset.sum_nonneg fun j _ => FinSubfieldOverData.binEntropyNonneg _
    rw [rangeIdentity_143]
    push_cast [Nat.cast_sub hL, pow_succ]
    unfold mvPolynomialInProof_4
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ L ^ k) hH]

theorem mvPolynomialNonpos : c.mvPolynomialInProof_4 ≤ 0 := by
  by_contra! hpos
  obtain ⟨B, hB⟩ := existsImpSub c.word
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * B / c.mvPolynomialInProof_4)
  rw [div_lt_iff₀ hpos] at hk
  have hr := hB.le _ (c.pairIdentity_3 hpos.le (2 * (k + 1)) (by omega) (k + 1) 0)
  have hs := powLeRange_2 (by omega : 0 < k + 1) (L := ((2 * (k + 1) : ℕ) : ℝ)) (by push_cast; ring)
  push_cast at hr hs
  have hp : (0 : ℝ) < (2 * (k + 1)) ^ (k + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs hpos.le, mul_lt_mul_of_pos_left hk hp, mul_pos hp hpos]

end SubWordMatrixWordData

end ArithmeticGaussianGeometry
end ArithmeticProofFramework
