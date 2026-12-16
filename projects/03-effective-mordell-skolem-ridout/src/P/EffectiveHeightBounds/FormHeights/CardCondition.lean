module
public import P.EffectiveHeightBounds.FormHeights.ComputableConditionCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace

theorem cardCondition_49 : CardCondition_42 := by
  intro K _ k y hsum hy
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy (funext h)
  let P : Finset (Fin k) → Prop := fun I => I.Nonempty ∧ (∀ i ∈ I, y i ≠ 0) ∧ ∑ i ∈ I, y i = 0
  have h₀ : P (Finset.univ.filter fun i => y i ≠ 0) := by
    refine ⟨⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩,
      fun i hi => (Finset.mem_filter.mp hi).2, ?_⟩
    rw [Finset.sum_filter_ne_zero]
    exact hsum
  obtain ⟨I, hI, hminImpl⟩ := Finset.exists_min_image (Finset.univ.filter P) Finset.card
    ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩⟩
  obtain ⟨hIneImpl, hMemPowerset, hInfinitePlaceBound⟩ := (Finset.mem_filter.mp hI).2
  refine ⟨I, ?_, hMemPowerset, hInfinitePlaceBound, ?_⟩
  · by_contra h
    obtain ⟨i, rfl⟩ : ∃ i, I = {i} := Finset.card_eq_one.mp (by have := hIneImpl.card_pos; omega)
    rw [Finset.sum_singleton] at hInfinitePlaceBound
    exact hMemPowerset i (Finset.mem_singleton_self i) hInfinitePlaceBound
  · intro J hJImpl hJne hNatDegreeIdentity_19
    have hJP : P J := ⟨hJne, fun i hi => hMemPowerset i (hJImpl.subset hi), hNatDegreeIdentity_19⟩
    have h₁ := hminImpl J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJP⟩)
    have h₂ := Finset.card_lt_card hJImpl
    omega

end Arithmetic.Roth.Subspace
