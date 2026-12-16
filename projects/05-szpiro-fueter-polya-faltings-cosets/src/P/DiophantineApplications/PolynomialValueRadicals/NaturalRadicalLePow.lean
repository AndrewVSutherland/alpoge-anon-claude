module
public import P.DiophantineApplications.PolynomialValueRadicals.CorollariesCondition2

@[expose] public section

namespace Corollaries

open AbcStatement

theorem naturalRadicalLePow {x b : ℕ} (h : ∀ p : ℕ, p.Prime → p ∣ x → p ≤ b) :
    naturalRadical x ≤ 4 ^ b := by
  classical
  calc naturalRadical x = ∏ p ∈ x.primeFactors, p := rfl
    _ ≤ ∏ p ∈ Finset.range (b + 1) with p.Prime, p := by
        apply Finset.prod_le_prod_of_subset_of_one_le
        · intro p hp
          rw [Nat.mem_primeFactors] at hp
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨Nat.lt_succ_of_le (h p hp.1 hp.2.1), hp.1⟩
        · intro p hp _
          exact (Finset.mem_filter.1 hp).2.one_lt.le
    _ = primorial b := rfl
    _ ≤ 4 ^ b := primorial_le_four_pow b

end Corollaries
