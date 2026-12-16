import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.KummerIndexBounds.AlgebraMapGalCondition

namespace DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem uMembership_12 (S : Finset (Ideal (𝓞 K))) (x : 𝓞 K) (u : Kˣ) (hu : (u : K) = (x : K))
    (hx : ∀ q : Ideal (𝓞 K), q.IsMaximal → Ideal.span {x} ≤ q → q ∈ S) :
    u ∈ ArtinReciprocity.NormIndex.subgroupInProof_31 K S := by
  classical
  simp only [ArtinReciprocity.NormIndex.subgroupInProof_31, Subgroup.mem_iInf]
  rintro q ⟨hqm, hqS⟩
  apply Subgroup.subset_closure
  refine ⟨x, 1, ?_, ?_, ?_, ?_⟩
  · intro hxq
    exact hqS (hx q hqm ((Ideal.span_singleton_le_iff_mem q).2 hxq))
  · intro h1
    exact hqm.ne_top ((Ideal.eq_top_iff_one q).2 h1)
  · simp [hu]
  · simp

end

end DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition
