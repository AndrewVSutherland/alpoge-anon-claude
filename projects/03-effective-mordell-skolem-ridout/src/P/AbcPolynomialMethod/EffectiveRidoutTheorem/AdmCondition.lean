module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.MinConditionCondition

@[expose] public section

namespace Arithmetic.Roth
open MvPolynomial

theorem valueEqZero_857 {S : Finset ℕ} {m : ℤ}
    (h : ∀ l : ℕ, l.Prime → l ∣ m.natAbs → l ∈ S) : natAbsPrimeFactors_6 S m = 0 := by
  unfold natAbsPrimeFactors_6
  have hE : m.natAbs.primeFactors \ S = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    intro l hl
    exact h l (Nat.prime_of_mem_primeFactors hl) (Nat.dvd_of_mem_primeFactors hl)
  rw [hE, Finset.sum_empty]

theorem admCondition_2 : AdmCondition_2 := by
  intro adm C hC n d t hn hd κ hκ F hF S hS x y hxy hm hallImpl
  by_cases hlt : Real.log (maxInProof_14 x y) < (C n d t : ℝ) * (1 + Real.log (IsOpenIsConnectedCondition F))
  · exact Or.inl hlt
  · right
    have hB := hC n d t hn hd κ hκ F hF S hS x y hxy hm (not_lt.mp hlt)
    rw [valueEqZero_857 hallImpl, zero_add] at hB
    exact hB

end Arithmetic.Roth
