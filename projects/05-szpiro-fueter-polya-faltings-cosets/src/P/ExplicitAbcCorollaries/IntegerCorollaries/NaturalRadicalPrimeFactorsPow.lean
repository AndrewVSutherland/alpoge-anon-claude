module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimeConditionCondition

@[expose] public section

namespace Corollaries

open AbcStatement

private lemma naturalRadicalPos (m : ℕ) : 0 < naturalRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma naturalRadicalBound (m n : ℕ) : naturalRadical (m * n) ≤ naturalRadical m * naturalRadical n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa [naturalRadical] using Nat.one_le_iff_ne_zero.2 (naturalRadicalPos n).ne'
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [naturalRadical] using Nat.one_le_iff_ne_zero.2 (naturalRadicalPos m).ne'
  classical
  rw [naturalRadical, Nat.primeFactors_mul hm hn, naturalRadical, naturalRadical, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma naturalRadicalLeN (m : ℕ) (hm : 0 < m) : naturalRadical m ≤ m :=
  Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

private lemma naturalRadicalBound_2 (m n : ℕ) (h : m ∣ n) (hn : n ≠ 0) : naturalRadical m ≤ naturalRadical n :=
  Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono h hn)
    fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le

theorem naturalRadicalPrimeFactorsPow : NaturalRadicalCondition :=
  ⟨naturalRadicalBound, fun m _ hk => by rw [naturalRadical, Nat.primeFactors_pow m hk.ne', naturalRadical], naturalRadicalLeN,
    naturalRadicalBound_2⟩

end Corollaries
