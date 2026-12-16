module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.IocConditionCondition

public section

namespace Arithmetic.IntegerAbcCorollaries

open AbcStatement

namespace NaturalRadicalCondition_5

private theorem powBoundInProof_1200 (p e : ℕ) (he : 1 ≤ e) :
    (if 2 ≤ e then p ^ e else 1) * p ^ 2 ≤ (p ^ e) ^ 2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · split_ifs <;> simp [Nat.zero_pow (by omega : 0 < e)]
  split_ifs with h2
  · rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right hp (by omega)
  · obtain rfl : e = 1 := by omega
    simp

private theorem primeFactorsIdentity_3 (m : ℕ) :
    primeFactorsFactorization_2 m = ∏ p ∈ m.primeFactors,
      (if 2 ≤ m.factorization p then p ^ m.factorization p else 1) := by
  rw [primeFactorsFactorization_2, Finset.prod_filter]

end NaturalRadicalCondition_5

open NaturalRadicalCondition_5 in
theorem hprodPrimeFactors : NaturalRadicalCondition_5 := by
  intro m hm
  have hprodImpl : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  calc primeFactorsFactorization_2 m * naturalRadical m ^ 2
      = ∏ p ∈ m.primeFactors,
          (if 2 ≤ m.factorization p then p ^ m.factorization p else 1) * p ^ 2 := by
        rw [primeFactorsIdentity_3, naturalRadical, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    _ ≤ ∏ p ∈ m.primeFactors, (p ^ m.factorization p) ^ 2 := by
        refine Finset.prod_le_prod fun p hp => powBoundInProof_1200 p _ ?_
        exact (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hm.ne'
          (Nat.dvd_of_mem_primeFactors hp))
    _ = m ^ 2 := by rw [Finset.prod_pow, hprodImpl]

end Arithmetic.IntegerAbcCorollaries
