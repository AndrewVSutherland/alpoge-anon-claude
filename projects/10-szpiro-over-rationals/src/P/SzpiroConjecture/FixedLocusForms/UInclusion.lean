module
public import P.SzpiroConjecture.FixedLocusForms.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem uInclusion_2 {U B : Set ℂ} (hU : IsOpen U)
    (hNeInProof : U.Nonempty) (hB : B.Countable) (hclImpl : closure U ⊆ B ∪ U) : Bᶜ ⊆ U := by
  have hconn : IsPreconnected Bᶜ :=
    (hB.isConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])).isPreconnected
  have rangeInProof_117 : (Bᶜ ∩ U).Nonempty := by
    obtain ⟨x, hx⟩ := (hB.dense_compl ℝ).inter_open_nonempty U hU hNeInProof
    exact ⟨x, hx.2, hx.1⟩
  refine hconn.subset_of_closure_inter_subset hU rangeInProof_117 ?_
  rintro x ⟨hxU, hxB⟩
  rcases hclImpl hxU with h | h
  · exact absurd h hxB
  · exact h

end Corollaries
