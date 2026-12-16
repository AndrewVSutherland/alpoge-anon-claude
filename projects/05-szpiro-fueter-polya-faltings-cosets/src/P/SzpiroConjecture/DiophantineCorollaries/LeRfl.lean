module

public import P.SzpiroConjecture.DiophantineCorollaries.BuchiDefinesSquaring

@[expose] public section

namespace Corollaries

private lemma powIdentity_1053 {M : ℕ}
    (hM : ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, IsBuchiSequence M x u ∧ u 0 = y) (x : ℤ) :
    ∃ u : ℕ → ℤ, IsBuchiSequence M x u ∧ u 0 = x ^ 2 :=
  (hM x (x ^ 2)).1 rfl

private lemma powIdentity_705 {M : ℕ}
    (hM : ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, IsBuchiSequence M x u ∧ u 0 = y) {x : ℤ}
    {u : ℕ → ℤ} (hu : IsBuchiSequence M x u) : u 0 = x ^ 2 :=
  (hM x (u 0)).2 ⟨u, hu, rfl⟩

theorem leRfl_25 : CorollariesCondition_102 := by
  intro M₀ hOneBound_23
  have hM := hOneBound_23 M₀ le_rfl
  intro x y z
  constructor
  · rintro rfl
    obtain ⟨u, hu, hu0⟩ := powIdentity_1053 hM (x + y)
    obtain ⟨v, hvImpl, hv0Impl⟩ := powIdentity_1053 hM x
    obtain ⟨w, hw, hw0⟩ := powIdentity_1053 hM y
    exact ⟨u, v, w, hu, hvImpl, hw, by rw [hu0, hv0Impl, hw0]; ring⟩
  · rintro ⟨u, v, w, hu, hvImpl, hw, h⟩
    rw [powIdentity_705 hM hu,
      powIdentity_705 hM hvImpl,
      powIdentity_705 hM hw] at h
    have h2 : 2 * (x * y) = 2 * z := by linear_combination h
    exact mul_left_cancel₀ two_ne_zero h2

end Corollaries
