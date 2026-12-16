module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ArtinLSeries.IsGaloisNonemptyOfSumNeZeroTheory
open ArtinLSeries.LocalResolutionData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : LocalResolutionData L) [DecidableEq (L ≃ₐ[ℚ] L)]

theorem idealInclusionIdentity_32 {F F' : MvPolynomialSubringCondition L} {τ : L ≃ₐ[ℚ] L} {j₁ : ℕ} (hj : j₁ < E.intermediateFieldAlgebraicClosure)
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) (k : ℕ) (μ : ℝ) :
    E.idealInclusion F' τ k μ = E.idealInclusion F τ k μ + if k = F τ j₁ then (E.framePre_2 j₁).indicator 1 μ else 0 := by
  subst hF
  unfold LocalResolutionData.idealInclusion
  have hsum : (∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, if j = j₁ then
      (if k = F τ j₁ then (E.framePre_2 j₁).indicator (1 : ℝ → ℝ≥0) μ else 0) else 0) =
      if k = F τ j₁ then (E.framePre_2 j₁).indicator (1 : ℝ → ℝ≥0) μ else 0 := by
    rw [Finset.sum_ite_eq']
    simp [hj]
  rw [← hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.update_self]
  by_cases hjj : j = j₁
  · subst hjj
    rw [Function.update_self, if_pos rfl]
    split_ifs <;> first | (exfalso; omega) | ring
  · rw [Function.update_of_ne hjj, if_neg hjj, add_zero]

theorem idealInclusionIdentity_23 {F F' : MvPolynomialSubringCondition L} {τ τ' : L ≃ₐ[ℚ] L} {j₁ : ℕ}
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) (h : τ' ≠ τ) :
    E.idealInclusion F' τ' = E.idealInclusion F τ' := by
  subst hF
  funext k μ
  unfold LocalResolutionData.idealInclusion
  rw [Function.update_of_ne h]

theorem idealInclusionBound_4 {F F' : MvPolynomialSubringCondition L} {τ : L ≃ₐ[ℚ] L} {j₁ : ℕ} (hj : j₁ < E.intermediateFieldAlgebraicClosure)
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) (k : ℕ) (μ : ℝ) :
    E.idealInclusion F τ k μ ≤ E.idealInclusion F' τ k μ ∧ E.idealInclusion F' τ (k + 1) μ ≤ E.idealInclusion F τ k μ := by
  refine ⟨?_, ?_⟩
  · rw [idealInclusionIdentity_32 E hj hF]
    exact le_self_add
  · subst hF
    unfold LocalResolutionData.idealInclusion
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Function.update_self]
    by_cases hjj : j = j₁
    · subst hjj
      rw [Function.update_self]
      split_ifs <;> first | (exfalso; omega) | exact le_rfl | positivity
    · rw [Function.update_of_ne hjj]
      split_ifs <;> first | (exfalso; omega) | exact le_rfl | positivity

theorem idealInclusionEqOne {F F' : MvPolynomialSubringCondition L} {τ : L ≃ₐ[ℚ] L} {j₁ : ℕ} (hj : j₁ < E.intermediateFieldAlgebraicClosure)
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) {k : ℕ} {μ : ℝ}
    (h : (E.idealInclusion F' τ k μ : ℝ) - E.idealInclusion F τ k μ ≠ 0) :
    μ ∈ E.framePre_2 j₁ ∧ (E.idealInclusion F' τ k μ : ℝ) - E.idealInclusion F τ k μ = 1 := by
  rw [idealInclusionIdentity_32 E hj hF] at h ⊢
  by_cases hk : k = F τ j₁
  · rw [if_pos hk] at h ⊢
    by_cases hμ : μ ∈ E.framePre_2 j₁
    · refine ⟨hμ, ?_⟩
      rw [Set.indicator_of_mem hμ]
      simp
    · exfalso
      apply h
      simp [hμ]
  · exfalso
    apply h
    rw [if_neg hk]
    simp

theorem expBound_154 {j : ℕ} {μ : ℝ} (h : μ ∈ E.framePre_2 j) :
    E.expInProof_12 j ≤ μ ∧ μ ≤ E.expInProof_12 j * Real.exp E.localResolutionData_2 := by
  simp only [LocalResolutionData.framePre_2, Set.mem_iUnion, exists_prop] at h
  obtain ⟨t, ht, hμ⟩ := h
  simp only [LocalResolutionData.framePre, Finset.mem_Ico] at ht
  have hη := E.g.hValuePos_2
  have hβ := E.g.hValuePos
  obtain ⟨h1, h2⟩ := hμ
  refine ⟨le_trans ?_ h1.le, le_trans h2 ?_⟩
  · unfold LocalResolutionData.expInProof_12
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
    have hjtImpl : ((j : ℝ) * E.N₁) ≤ t := by exact_mod_cast ht.1
    exact mul_le_mul_of_nonneg_right hjtImpl hη.le
  · have hM : t + 2 ≤ (j + 1) * E.N₁ := by
      have h' := ht.2
      generalize (j + 1) * E.N₁ = M at h' ⊢
      omega
    have hM' : (t : ℝ) + 2 ≤ ((j : ℝ) + 1) * E.N₁ := by exact_mod_cast hM
    unfold LocalResolutionData.expInProof_12 LocalResolutionData.localResolutionData_2
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
    nlinarith [mul_le_mul_of_nonneg_right hM' hη.le]

end ArtinLSeries.IsGaloisNonemptyOfSumNeZeroTheory

end
