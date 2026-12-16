module

public import P.SzpiroConjecture.TamagawaNumbers.CorollariesCondition

@[expose] public section

namespace Corollaries

private theorem primeInProof_38.qDvdY {R : Type*} [CommRing R] {q y c : R} (hq : Prime q)
    (hc : q ∣ c) (hyc : q ∣ y * (y + c)) : q ∣ y :=
  (hq.dvd_or_dvd hyc).elim id fun h => (dvd_add_left hc).1 h

theorem primePadicInt_2 : PrimeCondition_13 := by
  intro p _ y c k hc hyc
  have hp : Prime (p : ℤ_[p]) := PadicInt.prime_p
  induction k generalizing y c with
  | zero =>
    rw [zero_add, pow_one] at hc ⊢
    rw [mul_zero, zero_add, pow_one] at hyc
    exact primeInProof_38.qDvdY hp hc hyc
  | succ k ih =>
    obtain ⟨c', rfl⟩ := (dvd_pow_self _ (by omega)).trans hc
    obtain ⟨y', rfl⟩ := primeInProof_38.qDvdY hp (dvd_mul_right _ _)
      ((dvd_pow_self _ (by omega)).trans hyc)
    have hp0 : (p : ℤ_[p]) ≠ 0 := hp.ne_zero
    rw [pow_succ', mul_dvd_mul_iff_left hp0] at hc ⊢
    have hPointSubmoduleIdentity : (p : ℤ_[p]) ^ 2 * p ^ (2 * k + 1) ∣ p ^ 2 * (y' * (y' + c')) := by
      convert hyc using 1 <;> ring
    exact ih y' c' hc ((mul_dvd_mul_iff_left (pow_ne_zero 2 hp0)).1 hPointSubmoduleIdentity)

end Corollaries
