module
public import P.SzpiroConjecture.DiscriminantVolumes.CorollariesCondition

@[expose] public section

namespace Corollaries.ConductorCountBounds

private lemma infiniteExistsSubsetCardEq {α : Type*} {s : Set α} (B : ℝ)
    (h : ∀ t : Finset α, (t : Set α) ⊆ s → (t.card : ℝ) ≤ B) : s.Finite := by
  by_contra hs
  obtain ⟨t, htsImpl, htc⟩ := Set.Infinite.exists_subset_card_eq hs (⌈B⌉₊ + 1)
  have hB := h t htsImpl
  rw [htc] at hB
  push_cast at hB
  linarith [Nat.le_ceil B]

theorem primeCondition_15 : CorollariesCondition_124 := by
  intro C updateInProof_19 argumentInProof_15 onePointData argumentInProof_3 σ hσ n X hX
  set P : Set (ℤ × ℤ) := {q | PrimeCondition q.1 q.2 ∧ 0 < σ * negCubicDiscr q.1 q.2 ∧
    ((σ * negCubicDiscr q.1 q.2 : ℤ) : ℝ) ≤ X}
  set T₁ : Set (ℤ × ℤ) := {q | q ∈ corollariesInProof_20 σ X (X ^ 2) ∧ PrimeCondition q.1 q.2}
  set T₂ : Set (ℤ × ℤ) := {q | q ∈ P ∧ X ^ 2 < ((|q.1| ^ 3 : ℤ) : ℝ)}
  have hT₁ : T₁.Finite := (onePointData σ X (X ^ 2)).subset fun q hq => hq.1
  have hbound : ∀ t : Finset (ℤ × ℤ), (t : Set (ℤ × ℤ)) ⊆ T₂ →
      (t.card : ℝ) ≤ C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := fun t ht =>
    argumentInProof_3 σ hσ n X hX t fun q hq => ⟨(ht hq).1.1, (ht hq).1.2.1, (ht hq).1.2.2, (ht hq).2⟩
  have hT₂ : T₂.Finite := infiniteExistsSubsetCardEq _ hbound
  have hsplit : P = T₁ ∪ T₂ := by
    ext q
    simp only [P, T₁, T₂, corollariesInProof_20, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hred, hpos, hle⟩
      rcases le_or_gt ((|q.1| ^ 3 : ℤ) : ℝ) (X ^ 2) with h | h
      · exact Or.inl ⟨⟨hpos, hle, h⟩, hred⟩
      · exact Or.inr ⟨⟨hred, hpos, hle⟩, h⟩
    · rintro (⟨⟨hpos, hle, -⟩, hred⟩ | ⟨hP, -⟩)
      · exact ⟨hred, hpos, hle⟩
      · exact hP
  have hdisj : Disjoint T₁ T₂ :=
    Set.disjoint_left.mpr fun q h₁ h₂ => (not_lt.mpr h₁.1.2.2) h₂.2
  have hP : P.Finite := hsplit ▸ hT₁.union hT₂
  refine ⟨hP.toFinset, fun q => hP.mem_toFinset, ?_⟩
  have hcard : (hP.toFinset.card : ℝ) = T₁.ncard + T₂.ncard := by
    rw [← Set.ncard_eq_toFinset_card P hP, hsplit, Set.ncard_union_eq hdisj hT₁ hT₂]
    push_cast
    rfl
  have hNcardEqBy_2 : (T₂.ncard : ℝ) ≤ C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := by
    rw [Set.ncard_eq_toFinset_card T₂ hT₂]
    exact hbound _ (by simp)
  have hc : volumeToReal σ ≤ 1 := (argumentInProof_15 σ hσ).2.2.1
  have hpowImpl : X ^ ((2 : ℝ) / 3) ≤ X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hX (le_add_of_nonneg_right (by positivity))
  have hSystemIdentity : 0 ≤ X ^ ((2 : ℝ) / 3) := by positivity
  have hreg := updateInProof_19 σ hσ X hX
  rw [hcard, corollariesInProof_56]
  push_cast
  calc |(T₁.ncard : ℝ) + T₂.ncard - volumeToReal σ / corollariesInProof_44 * X ^ ((5 : ℝ) / 6)|
      ≤ |(T₁.ncard : ℝ) - volumeToReal σ / corollariesInProof_44 * X ^ ((5 : ℝ) / 6)| + T₂.ncard := by
        rw [add_sub_right_comm]
        refine (abs_add_le _ _).trans ?_
        rw [Nat.abs_cast]
    _ ≤ (512 * volumeToReal σ + 20) * X ^ ((2 : ℝ) / 3) +
        C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := add_le_add hreg hNcardEqBy_2
    _ ≤ (1044 + C n) * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := by
        nlinarith

end Corollaries.ConductorCountBounds
