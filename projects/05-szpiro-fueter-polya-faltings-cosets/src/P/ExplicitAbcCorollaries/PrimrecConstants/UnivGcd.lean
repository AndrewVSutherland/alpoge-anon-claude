module
public import P.ExplicitAbcCorollaries.PrimrecConstants.ComputableCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

namespace UnivGcdCondition_13

theorem pDvdA_2 {p A N : ℕ} (hp : p.Prime) {x : ℤ} (hx : x = (A : ℤ) ^ N ∨ x = -(A : ℤ) ^ N)
    (h : (p : ℤ) ∣ x) : p ∣ A := by
  have h' : (p : ℤ) ∣ ((A ^ N : ℕ) : ℤ) := by
    rcases hx with rfl | rfl
    · simpa using h
    · simpa using h
  exact hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp h')

end UnivGcdCondition_13

open UnivGcdCondition_13 in
theorem univGcd_4 : UnivGcdCondition_13 := by
  intro N A B A' B' hcop
  set v : Fin 4 → ℤ := ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] with hvImpl
  set g := Finset.univ.gcd v with hg
  have houseNonneg : 0 ≤ g := Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd)
  have hdvd : ∀ i, g ∣ v i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  have habs : g.natAbs = 1 := by
    refine Nat.eq_one_iff_not_exists_prime_dvd.mpr fun p hp hpg => hp.one_lt.ne' ?_
    have hLamIdentity_19 : (p : ℤ) ∣ g := Int.natCast_dvd.mpr hpg
    have key : ∀ i, (p : ℤ) ∣ v i := fun i => hLamIdentity_19.trans (hdvd i)
    exact hcop p (pDvdA_2 hp (Or.inl rfl) (key 0)) (pDvdA_2 hp (Or.inl rfl) (key 1))
      (pDvdA_2 hp (Or.inr rfl) (key 2)) (pDvdA_2 hp (Or.inr rfl) (key 3))
  omega

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
