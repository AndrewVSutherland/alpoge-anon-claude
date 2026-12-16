module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimeConditionCondition
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

namespace Corollaries

private theorem powDvdFactorial_2 {p n : ℕ} (hp : p.Prime) (hn : n < 2 * p) :
    ¬ p ^ 2 ∣ n.factorial := by
  have := Fact.mk hp
  have differentiableOnEqExp : Nat.log p n < 2 :=
    Nat.log_lt_of_lt_pow' two_ne_zero (hn.trans_le (by nlinarith [hp.two_le]))
  have hvalImpl : padicValNat p n.factorial = n / p := by
    simp [padicValNat_factorial differentiableOnEqExp]
  rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero n), hvalImpl]
  have : n / p < 2 := Nat.div_lt_of_lt_mul (by linarith)
  omega

theorem natAbsNatAbsPos : FactorialNatAbsCondition := by
  intro c z d n hd hc h
  by_contra! hle
  have hc1 : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  obtain ⟨p, hp, hlt, hle2⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have hpn : p ≤ n := by omega
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpc : ¬ (p : ℤ) ∣ c := fun hdvd => by
    have := Nat.le_of_dvd hc1 (Int.ofNat_dvd_left.mp hdvd)
    omega
  have hDistStrictBound : (p : ℤ) ∣ z := hpz.dvd_of_dvd_pow (n := d) <| h ▸
    dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hpn)) c
  have hsq : (p : ℤ) ^ 2 ∣ c * n.factorial :=
    h ▸ (pow_dvd_pow_of_dvd hDistStrictBound 2).trans (pow_dvd_pow z hd)
  have hSqrtEqSqrtNonneg := hpz.pow_dvd_of_dvd_mul_left 2 hpc hsq
  exact powDvdFactorial_2 (n := n) hp (by omega) (by exact_mod_cast hSqrtEqSqrtNonneg)

end Corollaries
