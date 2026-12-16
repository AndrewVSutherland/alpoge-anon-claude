module
public import P.ExplicitAbcCorollaries.SquarefreeGaps.NcardConditionFactorialCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

private theorem primeConditionIff (z n : ℕ) :
    PrimeCondition_29 z (n + z.factorial ^ 2) ↔ PrimeCondition_29 z n := by
  unfold PrimeCondition_29
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hpz => ?_
  have h : p ^ 2 ∣ z.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpz) 2
  rw [Nat.dvd_add_left h]

theorem factorialCondition_7 : FactorialCondition_7 := by
  intro z g m
  have e : ∀ i, m + z.factorial ^ 2 + i = m + i + z.factorial ^ 2 := fun i => by ring
  simp only [PrimeConditionCondition_10, e, primeConditionIff]

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
