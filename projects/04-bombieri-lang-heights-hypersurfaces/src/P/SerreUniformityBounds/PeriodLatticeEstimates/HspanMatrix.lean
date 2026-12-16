module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CorollariesCondition2

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_2

open Module Matrix

namespace LinearIndependentCardCondition

theorem linearIndepOnMemSubmodule_2 {ι X : Type} [Fintype ι] (F : ι → X → ℂ) :
    ∃ s : Finset ι, LinearIndepOn ℂ F (s : Set ι) ∧
      ∀ i, F i ∈ Submodule.span ℂ (F '' (s : Set ι)) := by
  classical
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun t : Finset ι => LinearIndepOn ℂ F (t : Set ι)) Finset.card
    ⟨∅, by simp⟩
  rw [Finset.mem_filter] at hs
  refine ⟨s, hs.2, fun i => ?_⟩
  by_cases hi : i ∈ s
  · exact Submodule.subset_span ⟨i, hi, rfl⟩
  · by_contra hspImpl
    have hinsImpl : LinearIndepOn ℂ F ((insert i s : Finset ι) : Set ι) := by
      rw [Finset.coe_insert, linearIndepOn_insert (by simpa using hi)]
      exact ⟨hs.2, hspImpl⟩
    have hle := hmax (insert i s) (by simpa using hinsImpl)
    rw [Finset.card_insert_of_notMem hi] at hle
    omega

theorem rankLeAdjoin {ι X : Type} [Fintype ι] (F : ι → X → ℂ) (x : ι → X) (s : Finset ι)
    (hspanImpl : ∀ i, F i ∈ Submodule.span ℂ (F '' (s : Set ι))) :
    (Matrix.of fun i j => F i (x j)).rank ≤ s.card := by
  classical
  let L : (X → ℂ) →ₗ[ℂ] (ι → ℂ) := LinearMap.funLeft ℂ ℂ x
  have mulLeAdd : ∀ i, L (F i) ∈ Submodule.span ℂ ((s.image fun k => L (F k) : Finset (ι → ℂ)) : Set (ι → ℂ)) := by
    intro i
    rw [Finset.coe_image, show (fun k => L (F k)) = ⇑L ∘ F from rfl, Set.image_comp,
      Submodule.span_image]
    exact Submodule.mem_map_of_mem (hspanImpl i)
  rw [Matrix.rank_eq_finrank_span_row]
  calc finrank ℂ (Submodule.span ℂ (Set.range (Matrix.of fun i j => F i (x j)).row))
      ≤ finrank ℂ (Submodule.span ℂ ((s.image fun k => L (F k) : Finset (ι → ℂ)) : Set (ι → ℂ))) := by
        apply Submodule.finrank_mono
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact mulLeAdd i
    _ ≤ (s.image fun k => L (F k)).card := finrank_span_finset_le_card _
    _ ≤ s.card := Finset.card_image_le

end LinearIndependentCardCondition

open LinearIndependentCardCondition in
theorem hspanMatrix : CorollariesCondition_257 := by
  intro hR ι X _ F x
  obtain ⟨s, hind, hspanImpl⟩ := linearIndepOnMemSubmodule_2 F
  refine ⟨s, hind, ?_⟩
  have h := hR ι (Matrix.of fun i j => F i (x j))
  have hrank : ((Matrix.of fun i j => F i (x j)).rank : ℝ) ≤ s.card := by
    exact_mod_cast rankLeAdjoin F x s hspanImpl
  have htrImpl : (Matrix.of fun i j => F i (x j)).trace = ∑ i, F i (x i) := by
    simp [Matrix.trace]
  rw [htrImpl] at h
  simp only [Matrix.of_apply] at h
  calc ‖∑ i, F i (x i)‖ ^ 2 ≤ _ := h
    _ ≤ s.card * ∑ i, ∑ j, ‖F i (x j)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hrank (by positivity)

end Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_2
