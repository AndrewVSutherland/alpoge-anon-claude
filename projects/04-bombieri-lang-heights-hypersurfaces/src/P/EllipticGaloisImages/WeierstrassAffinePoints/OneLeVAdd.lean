module
public import P.EllipticGaloisImages.WeierstrassAffinePoints.Subgroup

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

private theorem idealEqFinrank_2 {F : Type} [Field F] [NumberField F] (p : ℕ) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = p ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 F)) p, Algebra.norm_algebraMap,
    RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]

private theorem asIdealDvdIdeal_2 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime) (hpvImpl : (p : 𝓞 F) ∈ v.asIdeal) :
    ¬ v.asIdeal ^ (finrank ℚ F + 1) ∣ Ideal.span {(p : 𝓞 F)} := by
  intro hdvd
  have h1 : Ideal.absNorm v.asIdeal ∣ p ^ finrank ℚ F := by
    rw [← idealEqFinrank_2]
    exact map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.mpr hpvImpl)
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp h1
  have hk0Impl : k ≠ 0 := by
    rintro rfl
    exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa using hk))
  have h2 := map_dvd Ideal.absNorm hdvd
  rw [map_pow, idealEqFinrank_2, hk, ← pow_mul, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h2
  have : finrank ℚ F + 1 ≤ k * (finrank ℚ F + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hk0Impl)
  omega

theorem oneLeVAdd_3 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime) (hpvImpl : (p : 𝓞 F) ∈ v.asIdeal) :
    1 ≤ vAdd v (p : F) ∧ vAdd v (p : F) ≤ finrank ℚ F := by
  have hp0 : (p : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hvalImpl : v.valuation F (p : F) = v.intValuation (p : 𝓞 F) := by
    rw [← v.valuation_of_algebraMap (K := F)]
    simp
  have hNeInProof : v.intValuation (p : 𝓞 F) ≠ 0 := v.intValuation_ne_zero _ hp0
  have ha : WithZero.exp (WithZero.log (v.intValuation (p : 𝓞 F))) = v.intValuation (p : 𝓞 F) :=
    WithZero.exp_log hNeInProof
  have hordImpl : vAdd v (p : F) = -WithZero.log (v.intValuation (p : 𝓞 F)) := by
    rw [vAdd, hvalImpl]
  rw [hordImpl]
  have hle : WithZero.log (v.intValuation (p : 𝓞 F)) ≤ -1 := by
    have h := (v.intValuation_le_pow_iff_mem (p : 𝓞 F) 1).mpr (by simpa using hpvImpl)
    rw [← ha, Nat.cast_one, WithZero.exp_le_exp] at h
    exact h
  have hgeImpl : -(finrank ℚ F : ℤ) ≤ WithZero.log (v.intValuation (p : 𝓞 F)) := by
    by_contra hlt
    refine asIdealDvdIdeal_2 v hp hpvImpl ((v.intValuation_le_pow_iff_dvd _ _).mp ?_)
    rw [← ha, WithZero.exp_le_exp]
    push_cast
    omega
  constructor <;> omega

end Corollaries
