module
public import P.ExplicitAbcCorollaries.PrimrecConstants.PrimrecComputableCondition

public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open scoped Nat

namespace CardConditionRangeCondition

theorem mvPolynomialEqSum_9 (m : ℕ) (s : Finset ℕ) (hs : 2 ≤ s.card)
    (aevalInProof_80 : ∀ a ∈ s, ∀ b ∈ s, b ≤ a + m) :
    ∃ D : Finset ℕ, D ⊆ Finset.range (m + 1) ∧ D.card = s.card ∧
      ∃ x ∈ s, ∏ d ∈ D, (x + d) = ∏ a ∈ s, a := by
  have hNeInProof : s.Nonempty := Finset.card_pos.1 (by omega)
  have hminImpl : ∀ a ∈ s, s.min' hNeInProof ≤ a := fun a ha => s.min'_le a ha
  have hinj : Set.InjOn (fun a => a - s.min' hNeInProof) (s : Set ℕ) := by
    intro a ha b hb hab
    have := hminImpl a ha
    have := hminImpl b hb
    simp only at hab
    omega
  refine ⟨s.image (fun a => a - s.min' hNeInProof), ?_, Finset.card_image_of_injOn hinj,
    s.min' hNeInProof, s.min'_mem hNeInProof, ?_⟩
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hd
    have := aevalInProof_80 _ (s.min'_mem hNeInProof) a ha
    rw [Finset.mem_range]
    omega
  · rw [Finset.prod_image hinj]
    exact Finset.prod_congr rfl fun a ha => Nat.add_sub_cancel' (hminImpl a ha)

theorem oneLeX_3 (s : Finset ℕ) (n : ℕ) (hprodImpl : ∏ a ∈ s, a = n !) {x : ℕ}
    (hx : x ∈ s) : 1 ≤ x := by
  by_contra h0
  have hzeroImpl : ∏ a ∈ s, a = 0 := Finset.prod_eq_zero (i := x) hx (by omega)
  rw [hprodImpl] at hzeroImpl
  exact (Nat.factorial_pos n).ne' hzeroImpl

end CardConditionRangeCondition

open CardConditionRangeCondition in
theorem hprodPush : CardConditionRangeCondition := by
  intro K hK m n hn s hs hprodImpl
  by_contra hfarImpl
  push Not at hfarImpl
  obtain ⟨D, hsub, hcard, x, hx, hD⟩ := mvPolynomialEqSum_9 m s hs fun a ha b hb => hfarImpl a ha b hb
  have hle := hK m s.card hs D hsub hcard x n (oneLeX_3 s n hprodImpl hx) (hD.trans hprodImpl)
  have hlt : s.card < m + 2 := by
    have := Finset.card_le_card hsub
    rw [Finset.card_range, hcard] at this
    omega
  have hsum := Finset.single_le_sum (f := fun k => arithmeticExplicitInequalities_19 m k (K (k - 1)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hlt)
  unfold rangeInProof_20 at hn
  omega

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
