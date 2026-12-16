module
public import P.ExplicitAbcCorollaries.PrimrecConstants.NcardConditionFibCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries

open AbcStatement Corollaries

namespace FibPrimeFactorsCondition

theorem gDivisibility_6 {g n : ℕ} (hn : n ≠ 0) (hg : g ∣ n) (hgn : g < n) :
    ∃ l ∈ n.primeFactors, g ∣ n / l := by
  obtain ⟨k, rfl⟩ := hg
  have hk1Impl : k ≠ 1 := by
    rintro rfl
    simp at hgn
  obtain ⟨l, hl, j, rfl⟩ := Nat.exists_prime_and_dvd hk1Impl
  refine ⟨l, Nat.mem_primeFactors.2 ⟨hl, ⟨g * j, by ring⟩, hn⟩, ?_⟩
  rw [mul_left_comm, Nat.mul_div_cancel_left _ hl.pos]
  exact dvd_mul_right _ _

theorem pDvdFib {p m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hpmImpl : p ∣ Nat.fib m) (hpn : p ∣ Nat.fib n) :
    ∃ l ∈ n.primeFactors, p ∣ Nat.fib (n / l) := by
  have hpg : p ∣ Nat.fib (Nat.gcd m n) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd hpmImpl hpn
  have hgn : Nat.gcd m n < n := lt_of_le_of_lt (Nat.gcd_le_left n (by omega)) hmn
  obtain ⟨l, hl, hgl⟩ :=
    gDivisibility_6 (by omega) (Nat.gcd_dvd_right m n) hgn
  exact ⟨l, hl, hpg.trans (Nat.fib_dvd _ _ hgl)⟩

end FibPrimeFactorsCondition

open FibPrimeFactorsCondition in
theorem primeFactorsFib : FibPrimeFactorsCondition := by
  intro n hn h
  have hpos : ∀ l ∈ n.primeFactors, 0 < Nat.fib (n / l) := fun l hl =>
    Nat.fib_pos.2 (Nat.div_pos (Nat.le_of_mem_primeFactors hl) (Nat.pos_of_mem_primeFactors hl))
  refine Nat.le_of_dvd (Finset.prod_pos hpos) (Finset.prod_primes_dvd _
    (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).prime) fun p hp => ?_)
  obtain ⟨hp, hp1⟩ := Finset.mem_filter.1 hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hsq : ¬ p ^ 2 ∣ Nat.fib n := by
    rw [hpp.pow_dvd_iff_le_factorization (Nat.mem_primeFactors.1 hp).2.2, hp1]
    omega
  obtain ⟨m, hm1, hmn, hpmImpl⟩ : ∃ m, 1 ≤ m ∧ m < n ∧ p ∣ Nat.fib m := by
    by_contra! hc
    exact h p ⟨hpp, hdvd, hsq, hc⟩
  obtain ⟨l, hl, hplImpl⟩ := pDvdFib hm1 hmn hpmImpl hdvd
  exact hplImpl.trans (Finset.dvd_prod_of_mem _ hl)

end Arithmetic.IntegerAbcCorollaries
