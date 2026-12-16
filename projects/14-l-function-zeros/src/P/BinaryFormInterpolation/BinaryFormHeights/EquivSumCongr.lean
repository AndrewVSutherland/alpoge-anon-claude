module

public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub2
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights.LeBotIffAntiTheory

open ArithmeticProofFramework ZeroFreeHalfPlane ZeroFreeHalfPlane.Field RadialMetricAction ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

def equivSumCongr_4 (k b : ℕ) : (Fin k × Fin b) ⊕ ((Fin k × Fin (2 * b)) ⊕ (Fin k × Fin b)) ≃ Fin k × Fin (2 * (2 * b)) :=
  ((Equiv.sumCongr (Equiv.refl _) (Equiv.prodSumDistrib _ _ _).symm).trans
    (Equiv.prodSumDistrib _ _ _).symm).trans
    (Equiv.prodCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr (by ring)))))

theorem inlIdentity_124 {k b : ℕ} (v : Fin k) (i : Fin b) :
    equivSumCongr_4 k b (Sum.inl (v, i)) = (v, ⟨i, by omega⟩) :=
  Prod.ext (by simp [equivSumCongr_4]) (Fin.ext (by simp [equivSumCongr_4]))

theorem inrEqAdd_5 {k b : ℕ} (v : Fin k) (j : Fin (2 * b)) :
    equivSumCongr_4 k b (Sum.inr (Sum.inl (v, j))) = (v, ⟨b + j, by omega⟩) :=
  Prod.ext (by simp [equivSumCongr_4]) (Fin.ext (by simp [equivSumCongr_4]))

theorem inrEqAdd_3 {k b : ℕ} (v : Fin k) (j : Fin b) :
    equivSumCongr_4 k b (Sum.inr (Sum.inr (v, j))) = (v, ⟨b + (2 * b + j), by omega⟩) :=
  Prod.ext (by simp [equivSumCongr_4]) (Fin.ext (by simp [equivSumCongr_4]))

theorem mulEqSub_10 {k : ℕ} (u : Fin k → h.W.M.F) (b : ℕ) (hu : ∀ v, BinaryForms.IsIntegerStepWithin (u v) b) :
    ∃ σ : (Fin k × Fin b) ⊕ ((Fin k × Fin (2 * b)) ⊕ (Fin k × Fin b)) ≃ Fin k × Fin (2 * (2 * b)),
      subInProof_38 h u (2 * b) =
        ((⊥ : h.W.M.Sub (Fin k × Fin b)).directSum ((subInProof_38 h u b).directSum (⊤ : h.W.M.Sub (Fin k × Fin b)))).map
          (reindexMatrix L σ) := by
  refine ⟨equivSumCongr_4 k b, ?_⟩
  have hbot : ∀ (v : Fin k) (a : ℝ), (b : ℝ) + 1 ≤ a → (u v).step a = ⊥ := fun v a ha =>
    le_bot_iff.mp ((hu v).2.2 ▸ (u v).anti ha)
  have htop : ∀ (v : Fin k) (a : ℝ), a ≤ -(b : ℝ) → (u v).step a = ⊤ := fun v a ha =>
    top_le_iff.mp ((hu v).2.1 ▸ (u v).anti ha)
  have hmid : ∀ j : ℕ, ((2 * b : ℕ) : ℝ) - ((b + j : ℕ) : ℝ) = (b : ℝ) - (j : ℝ) := fun j => by
    push_cast; ring
  rw [EMapSumProdDistribTheory.matrixEqSel]
  ext x
  rw [SubmoduleSystem.Sub.selIff]
  unfold subInProof_38
  constructor
  · intro hx
    rw [BinaryForms.iffEquivIdentity] at hx
    refine ⟨x ∘ equivSumCongr_4 k b, ?_, by ext p; simp⟩
    rw [SubmoduleSystem.Sub.directSumSubmodulesIffInl, SubmoduleSystem.Sub.directSumSubmodulesIffInl]
    refine ⟨?_, ?_, ?_⟩
    · rw [SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot]
      funext ⟨v, i⟩
      have hxi := hx (equivSumCongr_4 k b (Sum.inl (v, i)))
      rw [inlIdentity_124] at hxi
      rw [hbot v _ (by have := i.isLt; push_cast; linarith [(by exact_mod_cast this : (i : ℝ) + 1 ≤ b)]),
        SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot] at hxi
      exact congrFun hxi ()
    · rw [BinaryForms.iffEquivIdentity]
      rintro ⟨v, j⟩
      have hxj := hx (equivSumCongr_4 k b (Sum.inr (Sum.inl (v, j))))
      rw [inrEqAdd_5] at hxj
      simp only at hxj
      rw [hmid] at hxj
      simpa [inrEqAdd_5] using hxj
    · rw [SubmoduleSystem.Sub.subEqTop_6]
      exact Submodule.mem_top
  · rintro ⟨y, hy, rfl⟩
    rw [SubmoduleSystem.Sub.directSumSubmodulesIffInl, SubmoduleSystem.Sub.directSumSubmodulesIffInl, SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot, BinaryForms.iffEquivIdentity] at hy
    obtain ⟨hy0, hy1, -⟩ := hy
    rw [BinaryForms.iffEquivIdentity]
    intro p
    rcases hs : (equivSumCongr_4 k b).symm p with ⟨v, i⟩ | ⟨v, j⟩ | ⟨v, j⟩
    · have hp : p = equivSumCongr_4 k b (Sum.inl (v, i)) := (Equiv.symm_apply_eq _).mp hs
      have h0 : y (Sum.inl (v, i)) = 0 := congrFun hy0 (v, i)
      simp only [Function.comp_apply, hs, h0]
      exact Submodule.zero_mem _
    · have hp : p = equivSumCongr_4 k b (Sum.inr (Sum.inl (v, j))) := (Equiv.symm_apply_eq _).mp hs
      have h1 := hy1 (v, j)
      simp only [Function.comp_apply, hs]
      rw [hp, inrEqAdd_5]
      simp only
      rw [hmid]
      exact h1
    · have hp : p = equivSumCongr_4 k b (Sum.inr (Sum.inr (v, j))) := (Equiv.symm_apply_eq _).mp hs
      simp only [Function.comp_apply, hs]
      rw [hp, inrEqAdd_3]
      simp only
      rw [htop v _ (by push_cast; linarith), SubmoduleSystem.Sub.subEqTop_6]
      exact Submodule.mem_top

end ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights.LeBotIffAntiTheory
