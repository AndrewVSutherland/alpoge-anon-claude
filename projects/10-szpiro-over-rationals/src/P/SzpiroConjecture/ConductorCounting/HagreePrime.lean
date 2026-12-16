module

public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds

private theorem conductorEqPrimes (A B : ℤ) :
    conductor (shortWeierstrass A B) = ∏ᶠ p : Nat.Primes, (p : ℕ) ^ primeHaveI p A B :=
  finprod_congr fun p ↦ by simp [primeHaveI, p.2]

private theorem pIdentity_76 {p : ℕ} (hp : p.Prime) :
    p = 2 ∨ p = 3 ∨ 5 ≤ p := by
  have h2 := hp.two_le
  have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
  omega

theorem hagreePrime : PrimeConditionCondition_41 := by
  intro primeFactorsInProof_6 A B hred hD
  have hagreeImpl : ∀ p : ℕ, p.Prime → 5 ≤ p → primeHaveI p A B = corollariesInProof_14 p A B :=
    fun p hp h5 ↦ primeFactorsInProof_6 p hp h5 A B (hred p hp) hD
  have hD' : (negCubicDiscr A B).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  set T : Finset ℕ := {p ∈ (negCubicDiscr A B).natAbs.primeFactors | 5 ≤ p} with hT
  have hprime : ∀ p ∈ insert 2 (insert 3 T), p.Prime := by
    simp only [Finset.mem_insert, hT, Finset.mem_filter, Nat.mem_primeFactors]
    rintro p (rfl | rfl | ⟨⟨hp, -⟩, -⟩)
    exacts [Nat.prime_two, Nat.prime_three, hp]
  have hsupp :
      Function.mulSupport (fun p : {p : ℕ // p.Prime} ↦ (p : ℕ) ^ primeHaveI p A B) ⊆
      ((insert 2 (insert 3 T)).subtype Nat.Prime : Set {p : ℕ // p.Prime}) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_subtype, Finset.mem_insert, hT, Finset.mem_filter,
      Nat.mem_primeFactors]
    rcases pIdentity_76 p.2 with h | h | h5
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    refine Or.inr (Or.inr ⟨⟨p.2, ?_, hD'⟩, h5⟩)
    by_contra hdvd
    refine hp ?_
    dsimp only
    simp [hagreeImpl p p.2 h5, corollariesInProof_14, show ¬ (p : ℕ) < 5 by omega, Int.natCast_dvd, hdvd]
  have hPowEqLeTrans_3 : (2 : ℕ) ∉ insert 3 T := by simp [hT]
  have realInProof_81 : (3 : ℕ) ∉ T := by simp [hT]
  rw [conductorEqPrimes]
  change ∏ᶠ p : {p : ℕ // p.Prime}, (p : ℕ) ^ primeHaveI p A B = _
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp,
    Finset.prod_subtype_eq_prod_filter (fun n : ℕ ↦ n ^ primeHaveI n A B),
    Finset.filter_true_of_mem hprime,
    Finset.prod_insert hPowEqLeTrans_3, Finset.prod_insert realInProof_81, corollariesConductorCount_3, natAbsPrimeFactors_2,
    ← hT, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  simp only [hT, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hp, hdvd, -⟩, h5⟩ := hp
  split_ifs with hA <;>
    simp [hagreeImpl p hp h5, corollariesInProof_14, show ¬ p < 5 by omega, Int.natCast_dvd, hdvd, hA]

end Corollaries.ConductorCount
