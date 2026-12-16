import P.AbcPolynomialMethod.Specialization.ClsSplits

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.primeAlgebraicNumbers
open NumberField IsDedekindDomain

namespace IntValuationEqOneIffPrimePowTheory

variable {L : Type} [Field L] [NumberField L]

theorem orderIdentity_2 (w : SharpInequalityReduction.heightOneSpectrum_3 L) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    SharpInequalityReduction.sInfMatrixGt w (a * b) =
    SharpInequalityReduction.sInfMatrixGt w a + SharpInequalityReduction.sInfMatrixGt w b := by
  unfold SharpInequalityReduction.sInfMatrixGt
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hb)]
  ring

theorem valuationIdentityEqZero {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hq : SharpInequalityReduction.AlgebraMapDefsCondition w q)
    {n : ℕ} (hn : ¬ q ∣ n) :
    SharpInequalityReduction.sInfMatrixGt w (n : L) = 0 := by
  have hcop : IsCoprime (q : 𝓞 L) (n : 𝓞 L) := by
    have h := (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq.1).2 hn)).map
        (Int.castRingHom (𝓞 L))
    simpa using h
  have hmem : (n : 𝓞 L) ∉ w.asIdeal := by
    intro h
    obtain ⟨u, v, huv⟩ := hcop
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (huv ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left u hq.2) (w.asIdeal.mul_mem_left v h)))
  have hvalImpl : w.valuation L (n : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 hmem
  simp [SharpInequalityReduction.sInfMatrixGt, hvalImpl]

theorem valuationIdentityEqPadicValNat {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hq : SharpInequalityReduction.AlgebraMapDefsCondition w q) {n : ℕ} (hn
    : n ≠ 0) :
    SharpInequalityReduction.sInfMatrixGt w (n : L) = padicValNat q n * SharpInequalityReduction.sInfMatrixGt w (q : L) := by
  have : Fact q.Prime := ⟨hq.1⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.1.ne_one
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero q)
  have hq0Impl : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have hpowImpl : SharpInequalityReduction.sInfMatrixGt w ((q : L) ^ k) = k * SharpInequalityReduction.sInfMatrixGt w (q : L) := by
    unfold SharpInequalityReduction.sInfMatrixGt
    rw [map_pow, WithZero.log_pow]
    simp
  rw [Nat.cast_mul, Nat.cast_pow, orderIdentity_2 w (pow_ne_zero k hq0Impl) (Nat.cast_ne_zero.2 hm0), hpowImpl,
    valuationIdentityEqZero hq hm, padicValNat.mul (pow_ne_zero k hq.1.ne_zero) hm0,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm]
  simp

theorem valuationIdentityEqPadicValRat_2 {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hq : SharpInequalityReduction.AlgebraMapDefsCondition w q) {r : ℚ} (hr
    : r ≠ 0) :
    SharpInequalityReduction.sInfMatrixGt w (r : L) = padicValRat q r * SharpInequalityReduction.sInfMatrixGt w (q : L) := by
  have hnum : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)
  have habs : SharpInequalityReduction.sInfMatrixGt w (r.num : L) = SharpInequalityReduction.sInfMatrixGt w (r.num.natAbs : L) := by
    unfold SharpInequalityReduction.sInfMatrixGt
    rcases Int.natAbs_eq r.num with h | h
    · rw [h]; simp
    · rw [h]; simp [Valuation.map_neg]
  have hdivImpl : SharpInequalityReduction.sInfMatrixGt w (r : L) = SharpInequalityReduction.sInfMatrixGt w (r.num : L) -
      SharpInequalityReduction.sInfMatrixGt w (r.den : L) := by
    rw [Rat.cast_def]
    unfold SharpInequalityReduction.sInfMatrixGt
    rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2
      (Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hr)))
      ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 r.den_nz))]
    ring
  rw [hdivImpl, habs, valuationIdentityEqPadicValNat hq hnum, valuationIdentityEqPadicValNat hq r.den_nz, padicValRat, padicValInt]
  push_cast
  ring

variable [IsGalois ℚ L]

end IntValuationEqOneIffPrimePowTheory

end ExplicitBounds.NumberFieldAbc.primeAlgebraicNumbers
