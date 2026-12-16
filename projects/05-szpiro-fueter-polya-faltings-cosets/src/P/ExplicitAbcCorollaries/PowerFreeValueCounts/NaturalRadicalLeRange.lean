module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.IocConditionCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries

open AbcStatement

namespace NaturalRadicalCondition_4

theorem naturalRadicalPos (m : ℕ) : 0 < naturalRadical m :=
  Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp

theorem naturalRadicalBound (a b : ℕ) : naturalRadical (a * b) ≤ naturalRadical a * naturalRadical b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Nat.le_mul_of_pos_right (naturalRadical 0) (naturalRadicalPos b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simpa using Nat.le_mul_of_pos_left (naturalRadical 0) (naturalRadicalPos a)
  unfold naturalRadical
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ hp =>
    Nat.pos_of_mem_primeFactors (Finset.mem_inter.mp hp).1)

end NaturalRadicalCondition_4

theorem naturalRadicalLeRange : NaturalRadicalCondition_4 := by
  intro s f
  induction s using Finset.induction_on with
  | empty => simp [naturalRadical]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (NaturalRadicalCondition_4.naturalRadicalBound _ _).trans (Nat.mul_le_mul_left _ ih)

end Arithmetic.IntegerAbcCorollaries
