module
public import P.SzpiroConjecture.ConductorCounting.CardConditionCondition

@[expose] public section

namespace Corollaries.ConductorCount

private lemma oneBound_372 (p e : ℕ) (A B : ℤ) : |corollariesInProof_19 p e A B| ≤ 1 := by
  unfold corollariesInProof_19
  split_ifs <;> simp

private lemma valuePos_252 (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : 0 < p) (e : ℕ) (A B : ℤ) :
    0 < corollariesConductorCount_2 f p e A B := by
  unfold corollariesConductorCount_2
  split_ifs <;> positivity

private lemma powBoundInProof_1354 (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : 1 ≤ p) (e : ℕ) (A B : ℤ) :
    corollariesConductorCount_2 f p e A B ≤ (p : ℝ) ^ e := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  unfold corollariesConductorCount_2
  split_ifs
  · exact one_le_pow₀ hp'
  all_goals
    exact (div_le_self (by positivity) (one_le_pow₀ hp')).trans
      (pow_le_pow_right₀ hp' (Nat.sub_le _ _))

theorem finsuppProdInProof_2 : FactorizationProdCondition := by
  intro f n A B
  refine ⟨?_, fun hn => ⟨?_, ?_⟩⟩
  · rw [factorizationProd, Finsupp.prod, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun p _ => oneBound_372 p _ A B
  · rw [factorizationProd_2, Finsupp.prod, Nat.support_factorization]
    exact Finset.prod_pos fun p hp =>
      valuePos_252 f (Nat.prime_of_mem_primeFactors hp).pos _ A B
  · rw [factorizationProd_2, Finsupp.prod, Nat.support_factorization]
    calc ∏ p ∈ n.primeFactors, corollariesConductorCount_2 f p (n.factorization p) A B
        ≤ ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p :=
          Finset.prod_le_prod₀ (fun p hp => (valuePos_252 f
            (Nat.prime_of_mem_primeFactors hp).pos _ A B).le) fun p hp =>
            powBoundInProof_1354 f (Nat.prime_of_mem_primeFactors hp).one_lt.le _ A B
      _ = n := by
        have h := Nat.prod_factorization_pow_eq_self (Nat.one_le_iff_ne_zero.mp hn)
        rw [Finsupp.prod, Nat.support_factorization] at h
        exact_mod_cast h

end Corollaries.ConductorCount
