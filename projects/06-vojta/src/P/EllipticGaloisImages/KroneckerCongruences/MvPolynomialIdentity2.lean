module
public import P.EllipticGaloisImages.KroneckerCongruences.PeriodPair

@[expose] public section
namespace Corollaries



theorem mvPolynomialIdentity_167 {ι : Type*} (l : ℕ) (hl : l.Prime) (s : Finset ι) :
    ∃ Φ : MvPolynomial ι ℤ, (∑ i ∈ s, MvPolynomial.X i) ^ l =
      ∑ i ∈ s, MvPolynomial.X i ^ l + (l : MvPolynomial ι ℤ) * Φ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [zero_pow hl.ne_zero]⟩
  | insert a s ha ih =>
    obtain ⟨Φ, hΦ⟩ := ih
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hl (MvPolynomial.X a : MvPolynomial ι ℤ)
      (∑ i ∈ s, MvPolynomial.X i)
    refine ⟨MvPolynomial.X a * (∑ i ∈ s, MvPolynomial.X i) * r + Φ, ?_⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hr, hΦ]
    ring

end Corollaries
