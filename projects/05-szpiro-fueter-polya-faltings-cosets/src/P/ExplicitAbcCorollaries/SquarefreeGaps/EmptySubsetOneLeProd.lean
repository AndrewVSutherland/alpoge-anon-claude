module
public import P.ExplicitAbcCorollaries.SquarefreeGaps.SquarefreeConditionCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries

open Finset

theorem emptySubsetOneLeProd : CardCondition_38 := by
  intro s k
  induction k generalizing s with
  | zero =>
    intro _ hs
    exact ⟨∅, empty_subset _, rfl, by simpa using Finset.one_le_prod hs⟩
  | succ k ih =>
    intro hcard hs
    have hNeInProof : s.Nonempty := card_pos.1 (by omega)
    have ha : s.min' hNeInProof ∈ s := min'_mem s hNeInProof
    have hle : ∀ p ∈ s, s.min' hNeInProof ≤ p := fun p hp => min'_le s p hp
    obtain ⟨t, htsImpl, htc⟩ := exists_subset_card_eq (s := s.erase (s.min' hNeInProof)) (n := 3)
      (by rw [card_erase_of_mem ha]; omega)
    obtain ⟨v, hvs, hvc, hvp⟩ := ih ((s.erase (s.min' hNeInProof)) \ t)
      (by rw [card_sdiff_of_subset htsImpl, card_erase_of_mem ha]; omega)
      (fun p hp => hs p (mem_of_mem_erase (mem_sdiff.1 hp).1))
    have hav : s.min' hNeInProof ∉ v := fun h => by simpa using (mem_sdiff.1 (hvs h)).1
    refine ⟨insert (s.min' hNeInProof) v, insert_subset ha
      (hvs.trans (sdiff_subset.trans (erase_subset _ _))), by rw [card_insert_of_notMem hav, hvc], ?_⟩
    have h3 : s.min' hNeInProof ^ 3 ≤ ∏ p ∈ t, p := by
      calc s.min' hNeInProof ^ 3 = ∏ _p ∈ t, s.min' hNeInProof := by simp [htc]
        _ ≤ ∏ p ∈ t, p := prod_le_prod fun p hp => hle p (mem_of_mem_erase (htsImpl hp))
    rw [prod_insert hav, mul_pow, ← mul_prod_erase s _ ha, ← prod_sdiff htsImpl]
    calc s.min' hNeInProof ^ 4 * (∏ p ∈ v, p) ^ 4
        ≤ s.min' hNeInProof * (s.min' hNeInProof ^ 3 * ∏ p ∈ (s.erase (s.min' hNeInProof)) \ t, p) := by
          rw [← mul_assoc, ← pow_succ']; exact Nat.mul_le_mul_left _ hvp
      _ ≤ s.min' hNeInProof * ((∏ p ∈ (s.erase (s.min' hNeInProof)) \ t, p) * ∏ p ∈ t, p) := by
          rw [mul_comm (∏ p ∈ (s.erase (s.min' hNeInProof)) \ t, p)]; gcongr

end Arithmetic.IntegerAbcCorollaries
