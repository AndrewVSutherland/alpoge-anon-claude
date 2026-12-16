module
public import P.ExplicitAbcCorollaries.SquarefreeGaps.SquarefreeConditionCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries

namespace SquarefreeCondition_2

theorem squarefreeBound (m : ℕ) : {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)}.Nonempty := by
  obtain ⟨p, hmp, hp⟩ := Nat.exists_infinite_primes (m + 1)
  refine ⟨p - m, by omega, ?_⟩
  rw [Nat.add_sub_cancel' (by omega)]
  exact hp.squarefree

theorem oneLeSquarefree (m : ℕ) : 1 ≤ sInfSquarefree m ∧ Squarefree (m + sInfSquarefree m) :=
  Nat.sInf_mem (squarefreeBound m)

end SquarefreeCondition_2

open SquarefreeCondition_2 in
theorem sInfLeLeAntisymm : SquarefreeCondition_2 := by
  intro m g hg
  constructor
  · rintro rfl
    refine ⟨(oneLeSquarefree m).2, fun i hi hig hsq => ?_⟩
    have hle : sInfSquarefree m ≤ i := Nat.sInf_le ⟨hi, hsq⟩
    omega
  · rintro ⟨hsq, hnot⟩
    apply le_antisymm
    · exact Nat.sInf_le (⟨hg, hsq⟩ : g ∈ {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)})
    · by_contra hlt
      rw [not_le] at hlt
      exact hnot _ (oneLeSquarefree m).1 hlt (oneLeSquarefree m).2

end Arithmetic.IntegerAbcCorollaries
