module
public import P.SzpiroConjecture.ModularParametrization.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries

private lemma denDivisibility_11 {p n : ℕ} (z : ℤ) (hpn : ¬ p ∣ n) :
    ¬ p ∣ ((z : ℚ) / n).den := by
  intro h
  apply hpn
  have hd : (((z : ℚ) / n).den : ℤ) ∣ (n : ℤ) := by
    rw [show ((z : ℚ) / n) = Rat.divInt z n by rw [Rat.divInt_eq_div]; push_cast; rfl]
    exact Rat.den_dvd z n
  exact Int.natCast_dvd_natCast.mp ((Int.natCast_dvd_natCast.mpr h).trans hd)

private lemma powEqZero_55 (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) (ha : PrimeCardZModCondition W a)
    {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p * ((a (p * m) : ℚ) / ((p * m : ℕ) : ℚ)) -
        (if p ∣ p * m then cardZMod W p * ((a (p * m / p) : ℚ) / ((p * m / p : ℕ) : ℚ)) else 0) +
        (if p ^ 2 ∣ p * m then
          corollariesInProof_16 W p * ((a (p * m / p ^ 2) : ℚ) / ((p * m / p ^ 2 : ℕ) : ℚ))
        else 0)) = 0 := by
  have hp0 : 0 < p := hp.pos
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdivImpl : p * m / p = m := Nat.mul_div_cancel_left m hp0
  have hsq : p ^ 2 ∣ p * m ↔ p ∣ m := by
    rw [pow_two]; exact Nat.mul_dvd_mul_iff_left hp0
  have hPowIdentity_298 : p * m / p ^ 2 = m / p := by
    rw [pow_two, Nat.mul_div_mul_left m p hp0]
  rw [ite_eq_left (dvd_mul_right p m), hdivImpl, hPowIdentity_298]
  have hrel := ha.2.2 p m hp
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hmqImpl : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  by_cases hpmImpl : p ∣ m
  · obtain ⟨k, rfl⟩ := hpmImpl
    have hk : k ≠ 0 := by rintro rfl; simp at hm
    have hAddLeB : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    rw [ite_eq_left (hsq.mpr (dvd_mul_right p k)), Nat.mul_div_cancel_left k hp0]
    rw [ite_eq_left (dvd_mul_right p k), Nat.mul_div_cancel_left k hp0] at hrel
    have hq : (a (p * (p * k)) : ℚ) =
        cardZMod W p * a (p * k) - corollariesInProof_16 W p * p * a k := by exact_mod_cast hrel
    push_cast
    rw [hq]
    field_simp
    ring
  · rw [ite_eq_right (fun h => hpmImpl (hsq.mp h))]
    rw [ite_eq_right hpmImpl] at hrel
    have hq : (a (p * m) : ℚ) = cardZMod W p * a m := by
      rw [sub_zero] at hrel; exact_mod_cast hrel
    push_cast
    rw [hq]
    field_simp
    ring

theorem coeffMkZeroDiv : WeierstrassCurvePowerSeriesCondition := by
  intro W a ha p n hp
  simp only [coeff_mk]
  by_cases hpn : p ∣ n
  · obtain ⟨m, rfl⟩ := hpn
    rw [powEqZero_55 W a ha hp m, zero_div, Rat.den_zero]
    exact hp.not_dvd_one
  · have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hsq : ¬ p ^ 2 ∣ n := fun h => hpn ((dvd_pow_self p two_ne_zero).trans h)
    rw [ite_eq_right hpn, ite_eq_right hsq, sub_zero, add_zero, mul_div_cancel_left₀ _ hpq]
    exact denDivisibility_11                 (a n) hpn

end Corollaries
