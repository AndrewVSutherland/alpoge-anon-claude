module
public import P.ExplicitAbcCorollaries.SquarefreeGaps.SquarefreeConditionCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries

theorem squarefreeCondition : SquarefreeCondition_3 := by
  intro m t hm hrunImpl
  obtain ⟨p, hp, hmp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  by_contra hle
  have hsq := hrunImpl (p - m) (by omega) (by omega)
  rw [show m + (p - m) = p by omega] at hsq
  exact hsq hp.squarefree

end Arithmetic.IntegerAbcCorollaries
