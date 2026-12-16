module
public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition2

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds Filter

private lemma oneBound_476 (initInProof_2 : AlgebraMapAdjoinCondition) (f : ℕ → ℤ → ℤ → ℕ) (p : Nat.Primes)
    (h2 : (p : ℕ) ≠ 2) (h3 : (p : ℕ) ≠ 3) : 1 ≤ towerConstantsMax f p := by
  have h5 : 5 ≤ (p : ℕ) := p.2.five_le_of_ne_two_of_ne_three h2 h3
  rw [towerConstantsMax, ite_eq_right (by omega)]
  exact (initInProof_2 p h5).2.2

private lemma mulLeProd (initInProof_2 : AlgebraMapAdjoinCondition) (threeInProof : HasSumRangeCondition)
    (f : ℕ → ℤ → ℤ → ℕ) (two three : Nat.Primes) (h2 : (two : ℕ) = 2) (h3 : (three : ℕ) = 3)
    (s : Finset Nat.Primes) (hs : {two, three} ⊆ s) :
    rangeInProof_40 f 2 * rangeInProof_40 f 3 ≤ ∏ p ∈ s, towerConstantsMax f p := by
  have hrestImpl : 1 ≤ ∏ p ∈ s \ {two, three}, towerConstantsMax f p := by
    refine Finset.one_le_prod₀ fun p hp => ?_
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    exact oneBound_476 initInProof_2 f p (fun h => hp.2.1 (Subtype.ext (h.trans h2.symm)))
      (fun h => hp.2.2 (Subtype.ext (h.trans h3.symm)))
  have hNeInProof : two ≠ three := ne_of_apply_ne (fun p : Nat.Primes => (p : ℕ)) (by omega)
  rw [← Finset.prod_sdiff hs, Finset.prod_pair hNeInProof, h2, h3, towerConstantsMax, towerConstantsMax,
    ite_eq_left (by norm_num), ite_eq_left (by norm_num)]
  have hw2Impl := (threeInProof f 2 (Or.inl rfl)).2.1
  have hPowIdentity_11 := (threeInProof f 3 (Or.inr rfl)).2.1
  exact le_mul_of_one_le_left (mul_pos hw2Impl hPowIdentity_11).le hrestImpl

theorem mulPosAddPos : CorollariesConductorCountCondition_18 := by
  intro argumentInProof_9 initInProof_2 threeInProof argumentInProof_15 f hf
  obtain ⟨hmul, -⟩ := argumentInProof_9 f hf
  refine ⟨hmul, mul_pos ?_ ?_⟩
  · exact add_pos (argumentInProof_15 1 (Or.inl rfl)).2.1 (argumentInProof_15 (-1) (Or.inr rfl)).2.1
  · have hw2Impl := (threeInProof f 2 (Or.inl rfl)).2.1
    have hPowIdentity_11 := (threeInProof f 3 (Or.inr rfl)).2.1
    exact (mul_pos hw2Impl hPowIdentity_11).trans_le <| ge_of_tendsto hmul.hasProd <|
      (eventually_ge_atTop _).mono <|
        mulLeProd initInProof_2 threeInProof f ⟨2, Nat.prime_two⟩ ⟨3, Nat.prime_three⟩ rfl rfl

end Corollaries.ConductorCount
