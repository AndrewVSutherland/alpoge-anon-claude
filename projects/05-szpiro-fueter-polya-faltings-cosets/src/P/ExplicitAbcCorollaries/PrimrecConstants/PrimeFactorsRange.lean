module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.ArithmeticCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries

open AbcStatement Corollaries

theorem primeFactorsRange : NaturalRadicalCondition_3 := by
  intro m
  have hsub : m.primeFactors ⊆ (Finset.range (primeFactorsSup m + 1)).filter Nat.Prime := by
    intro p hp
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ?_), Nat.prime_of_mem_primeFactors hp⟩
    exact Finset.le_sup (f := id) hp
  calc naturalRadical m = ∏ p ∈ m.primeFactors, p := rfl
    _ ≤ ∏ p ∈ (Finset.range (primeFactorsSup m + 1)).filter Nat.Prime, p :=
      Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => (Finset.mem_filter.1 hp).2.one_le
    _ = primorial (primeFactorsSup m) := rfl
    _ ≤ 4 ^ primeFactorsSup m := primorial_le_four_pow _

end Arithmetic.IntegerAbcCorollaries
