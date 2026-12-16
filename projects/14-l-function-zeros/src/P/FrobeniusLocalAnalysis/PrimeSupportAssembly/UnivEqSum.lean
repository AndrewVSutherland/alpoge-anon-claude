module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.FlatBlock

@[expose] public section

noncomputable section

open scoped BigOperators NNReal

namespace ArtinLSeries.SInfNonnegSumSubtypeTheory

open ArtinLSeries.LocalResolutionData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {E : LocalResolutionData L} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}

theorem flatEqZero_2 (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) (hj : E.framePre_2 j = ∅) :
    E.flat a₀ (S k) τ j = 0 := by
  simp [LocalResolutionData.flat, hj]

theorem flatLeLog (h : LocalResolutionDataNatSumLeFlatData E a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) {μ : ℝ}
    (hμ : μ ∈ E.framePre_2 j) : (E.flat a₀ (S k) τ j : ℝ) ≤ S k τ (Real.log (a₀ / μ)) := by
  have hb : BddBelow ((fun μ => S k τ (Real.log (a₀ / μ))) '' E.framePre_2 j) :=
    ⟨0, by rintro _ ⟨μ', -, rfl⟩; exact h.nonneg _ _ _⟩
  have h0 : 0 ≤ sInf ((fun μ => S k τ (Real.log (a₀ / μ))) '' E.framePre_2 j) :=
    Real.sInf_nonneg (by rintro _ ⟨μ', -, rfl⟩; exact h.nonneg _ _ _)
  exact (Nat.floor_le h0).trans (csInf_le hb ⟨μ, hμ, rfl⟩)

theorem flatLeM_2 (h : LocalResolutionDataNatSumLeFlatData E a₀ S n J) {M : ℝ} (hM0Impl : 0 ≤ M)
    (hM : ∀ τ u, ∑ i ∈ Finset.range (E.intermediateFieldAlgebraicClosure + 1), ∑ k, S k (E.frameInProof ^ i * τ) (u + i * Real.log E.P) ≤ M)
    (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : (E.flat a₀ (S k) τ j : ℝ) ≤ M := by
  rcases (E.framePre_2 j).eq_empty_or_nonempty with hj | ⟨μ, hμ⟩
  · rw [flatEqZero_2 k τ j hj]
    simpa using hM0Impl
  · refine (flatLeLog h k τ j hμ).trans ?_
    have hnn : ∀ (i : ℕ) (k' : κ), 0 ≤ S k' (E.frameInProof ^ i * τ) (Real.log (a₀ / μ) + i * Real.log E.P) :=
      fun i k' => h.nonneg _ _ _
    have h1 : S k τ (Real.log (a₀ / μ)) ≤
        ∑ k', S k' (E.frameInProof ^ (0 : ℕ) * τ) (Real.log (a₀ / μ) + ((0 : ℕ) : ℝ) * Real.log E.P) := by
      have := Finset.single_le_sum (f := fun k' => S k' (E.frameInProof ^ (0 : ℕ) * τ)
        (Real.log (a₀ / μ) + ((0 : ℕ) : ℝ) * Real.log E.P)) (fun k' _ => hnn 0 k') (Finset.mem_univ k)
      simpa using this
    have h2 := Finset.single_le_sum (f := fun i : ℕ => ∑ k', S k' (E.frameInProof ^ i * τ)
      (Real.log (a₀ / μ) + (i : ℝ) * Real.log E.P))
      (fun i _ => Finset.sum_nonneg fun k' _ => hnn i k') (Finset.mem_range.2 (Nat.succ_pos E.intermediateFieldAlgebraicClosure))
    exact h1.trans (h2.trans (hM τ _))

theorem flatEqZero (h : LocalResolutionDataNatSumLeFlatData E a₀ S n J) {k k' : κ} (hk : k ≠ k') (τ : L ≃ₐ[ℚ] L) (j : ℕ)
    (hf : E.flat a₀ (S k) τ j ≠ 0) : E.flat a₀ (S k') τ j = 0 := by
  by_contra hf'
  rcases (E.framePre_2 j).eq_empty_or_nonempty with hj | ⟨μ, hμ⟩
  · exact hf (flatEqZero_2 k τ j hj)
  · have h1 : (1 : ℝ) ≤ S k τ (Real.log (a₀ / μ)) :=
      le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hf) (flatLeLog h k τ j hμ)
    have h1Impl : (1 : ℝ) ≤ S k' τ (Real.log (a₀ / μ)) :=
      le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hf') (flatLeLog h k' τ j hμ)
    rcases h.disjointSpan k k' τ (Real.log (a₀ / μ)) hk with h0 | h0 <;> linarith

open Classical in
theorem flatLeM (h : LocalResolutionDataNatSumLeFlatData E a₀ S n J) {M : ℝ}
    (hM : ∀ τ u, ∑ i ∈ Finset.range (E.intermediateFieldAlgebraicClosure + 1), ∑ k, S k (E.frameInProof ^ i * τ) (u + i * Real.log E.P) ≤ M)
    (V : (L ≃ₐ[ℚ] L) × ℕ) : (E.univRange (fun τ j => ∑ k, E.flat a₀ (S k) τ j) V : ℝ) ≤ M := by
  have := LocalResolutionData.univLeM_3 h hM V
  unfold LocalResolutionData.univRange
  push_cast
  rw [Finset.sum_comm]
  exact this

theorem univEqSum_2 {ι : Type} [DecidableEq ι] (detEqFromCols : κ → ι) (b : ι) {M : Type*} [AddCommMonoid M]
    (g : κ → M) : ∑ k ∈ Finset.univ.filter (fun k => detEqFromCols k = b), g k = ∑ k : {k // detEqFromCols k = b}, g k.1 :=
  Finset.sum_subtype _ (by simp) g

end ArtinLSeries.SInfNonnegSumSubtypeTheory
