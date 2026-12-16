module
public import P.ExplicitAbcCorollaries.PrimrecConstants.NcardConditionFibCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries

private theorem powDvdFib {p n k : ℕ} (hpn : p ∣ Nat.fib n)
    (hc : (Nat.fib (n * k) : ℤ) ≡ k * Nat.fib n * Nat.fib (n + 1) ^ (k - 1) [ZMOD (Nat.fib n : ℤ) ^ 2])
    (hk2Impl : p ^ 2 ∣ Nat.fib (n * k)) :
    p ^ 2 ∣ k * Nat.fib n * Nat.fib (n + 1) ^ (k - 1) := by
  have d1 : (p : ℤ) ^ 2 ∣ (Nat.fib n : ℤ) ^ 2 :=
    pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.2 hpn) 2
  have d2 : (p : ℤ) ^ 2 ∣ (Nat.fib (n * k) : ℤ) := by exact_mod_cast Int.natCast_dvd_natCast.2 hk2Impl
  have d3 := dvd_add (dvd_trans d1 hc.dvd) d2
  rw [sub_add_cancel] at d3
  exact_mod_cast d3

private theorem fibDivisibility {p n j : ℕ} (hp : p.Prime) (hpn : p ∣ Nat.fib n) :
    ¬ p ∣ Nat.fib (n + 1) ^ j := by
  intro h
  have h1 := hp.dvd_of_dvd_pow h
  have hg : p ∣ Nat.gcd (Nat.fib n) (Nat.fib (n + 1)) := Nat.dvd_gcd hpn h1
  rw [(Nat.fib_coprime_fib_succ n).gcd_eq_one] at hg
  exact hp.ne_one (Nat.dvd_one.mp hg)

theorem eqZeroOrPosAbsurd_7 : FibZMODConditionCondition := by
  intro h p n k hp hpn fibInProof_3 hpk hk2Impl
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact absurd (dvd_zero p) hpk
    · exact hk
  have d := powDvdFib hpn (h n k hk) hk2Impl
  obtain ⟨m, hm⟩ := hpn
  have hpmImpl : ¬ p ∣ m := by
    rintro ⟨l, rfl⟩
    exact fibInProof_3 ⟨l, by rw [hm]; ring⟩
  rw [hm, show k * (p * m) * Nat.fib (n + 1) ^ (k - 1) = p * (k * m * Nat.fib (n + 1) ^ (k - 1)) by
    ring, pow_two] at d
  have d' := (Nat.mul_dvd_mul_iff_left hp.pos).1 d
  rcases hp.dvd_mul.1 d' with h1 | h1
  · rcases hp.dvd_mul.1 h1 with h2 | h2
    · exact hpk h2
    · exact hpmImpl h2
  · exact fibDivisibility hp ⟨m, hm⟩ h1

end Arithmetic.IntegerAbcCorollaries
