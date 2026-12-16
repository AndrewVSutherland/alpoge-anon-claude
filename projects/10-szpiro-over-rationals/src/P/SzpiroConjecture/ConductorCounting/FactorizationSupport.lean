module

public import P.SzpiroConjecture.ConductorCounting.CardConditionCondition

@[expose] public section

namespace Corollaries.ConductorCount

private theorem factorizationDvdPow (n p : ℕ) :
    (p : ℤ) ^ (6 * n.factorization p) ∣ (n : ℤ) ^ 6 := by
  have h := pow_dvd_pow_of_dvd (Nat.ordProj_dvd n p) 6
  rw [← pow_mul, mul_comm] at h
  exact_mod_cast h

theorem factorizationSupport : PrimeZMODConditionZMODCondition := by
  intro hloc f hf n A B A' B' hA hB
  have hfac : ∀ p ∈ n.factorization.support,
      corollariesInProof_19 p (n.factorization p) A B = corollariesInProof_19 p (n.factorization p) A' B' ∧
        (corollariesInProof_19 p (n.factorization p) A B ≠ 0 →
          corollariesConductorCount_2 f p (n.factorization p) A B = corollariesConductorCount_2 f p (n.factorization p) A' B') :=
    fun p hp ↦ hloc f hf p (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)) _
      A B A' B' (hA.of_dvd (factorizationDvdPow n p))
      (hB.of_dvd (factorizationDvdPow n p))
  refine ⟨Finsupp.prod_congr fun p hp ↦ (hfac p hp).1, fun hs ↦ ?_⟩
  unfold factorizationProd Finsupp.prod at hs
  exact Finsupp.prod_congr fun p hp ↦ (hfac p hp).2 (Finset.prod_ne_zero_iff.mp hs p hp)

end Corollaries.ConductorCount
