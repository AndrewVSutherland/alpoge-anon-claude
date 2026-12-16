module
public import P.AbcRelativeForms.PadicValuations.NormNormNeZeroIff
public import P.AbcRelativeForms.PadicValuations.ArithmeticSubmoduleMatrixCondition
public import P.AbcRelativeForms.PadicValuations.ClsSupport

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open Arithmetic.WittVectorMethod.Core NumberField IsDedekindDomain

namespace TsumEqFinsumNormEqProdTheory

variable {L : Type} [Field L] [NumberField L]

theorem orderIdentity_2 (w : PrImpl L) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : valuationIdentity w (a * b) = valuationIdentity w a + valuationIdentity w b := by
  unfold valuationIdentity
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hb)]
  ring

theorem cardGt_6 {ι : Type} (w : PrImpl L) (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ≠ 0) :
    valuationIdentity w (∏ i ∈ s, f i) = ∑ i ∈ s, valuationIdentity w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valuationIdentity]
  | insert a s hasImpl ih =>
    rw [Finset.prod_insert hasImpl, Finset.sum_insert hasImpl,
      orderIdentity_2 w (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem valuationIdentityEqZero {w : PrImpl L} {q : ℕ} (hq : Over w q) {n : ℕ} (hn : ¬ q ∣ n) :
    valuationIdentity w (n : L) = 0 := by
  have hcop : IsCoprime (q : 𝓞 L) (n : 𝓞 L) := by
    have h := (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq.1).2 hn)).map (Int.castRingHom (𝓞 L))
    simpa using h
  have hmem : (n : 𝓞 L) ∉ w.asIdeal := by
    intro h
    obtain ⟨u, v, huv⟩ := hcop
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (huv ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left u hq.2) (w.asIdeal.mul_mem_left v h)))
  have hvalImpl : w.valuation L (n : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 hmem
  simp [valuationIdentity, hvalImpl]

theorem valuationIdentityEqPadicValNat {w : PrImpl L} {q : ℕ} (hq : Over w q) {n : ℕ} (hn : n ≠ 0) :
    valuationIdentity w (n : L) = padicValNat q n * valuationIdentity w (q : L) := by
  have : Fact q.Prime := ⟨hq.1⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.1.ne_one
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero q)
  have hq0Impl : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have hpowImpl : valuationIdentity w ((q : L) ^ k) = k * valuationIdentity w (q : L) := by
    unfold valuationIdentity
    rw [map_pow, WithZero.log_pow]
    simp
  rw [Nat.cast_mul, Nat.cast_pow, orderIdentity_2 w (pow_ne_zero k hq0Impl) (Nat.cast_ne_zero.2 hm0), hpowImpl,
    valuationIdentityEqZero hq hm, padicValNat.mul (pow_ne_zero k hq.1.ne_zero) hm0,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm]
  simp

theorem valuationIdentityEqPadicValRat_2 {w : PrImpl L} {q : ℕ} (hq : Over w q) {r : ℚ} (hr : r ≠ 0) :
    valuationIdentity w (r : L) = padicValRat q r * valuationIdentity w (q : L) := by
  have hnum : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)
  have habs : valuationIdentity w (r.num : L) = valuationIdentity w (r.num.natAbs : L) := by
    unfold valuationIdentity
    rcases Int.natAbs_eq r.num with h | h
    · rw [h]; simp
    · rw [h]; simp [Valuation.map_neg]
  have hdivImpl : valuationIdentity w (r : L) = valuationIdentity w (r.num : L) - valuationIdentity w (r.den : L) := by
    rw [Rat.cast_def]
    unfold valuationIdentity
    rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 (Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hr)))
      ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 r.den_nz))]
    ring
  rw [hdivImpl, habs, valuationIdentityEqPadicValNat hq hnum, valuationIdentityEqPadicValNat hq r.den_nz, padicValRat, padicValInt]
  push_cast
  ring

theorem valueNeZero_150 {w : PrImpl L} {q : ℕ} (hq : Over w q) : valuationIdentity w (q : L) ≠ 0 := by
  have hq0Impl : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hq.2
  have differentiableOnEqExp := (WithZero.log_lt_log ((Valuation.ne_zero_iff _).2 hq0Impl) one_ne_zero).2 hlt
  rw [WithZero.log_one] at differentiableOnEqExp
  unfold valuationIdentity
  omega

variable [IsGalois ℚ L]

theorem sumEqPadicValRat_2 {w : PrImpl L} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) :
    ∑ᶠ g : L ≃ₐ[ℚ] L, pMemIdeal w q (g y) = padicValRat q (Algebra.norm ℚ y) := by
  have hN : Algebra.norm ℚ y ≠ 0 := Algebra.norm_ne_zero_iff.2 hy
  have hsum : ∑ g : L ≃ₐ[ℚ] L, valuationIdentity w (g y) = padicValRat q (Algebra.norm ℚ y) * valuationIdentity w (q : L) := by
    rw [← cardGt_6 w _ _ fun g _ => (map_ne_zero g).2 hy, ← Algebra.norm_eq_prod_automorphisms,
      eq_ratCast, valuationIdentityEqPadicValRat_2 hq hN]
  have hNeInProof : (valuationIdentity w (q : L) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (valueNeZero_150 hq)
  rw [finsum_eq_sum_of_fintype]
  unfold pMemIdeal
  rw [← Finset.sum_div, ← Int.cast_sum, hsum, Int.cast_mul, mul_div_cancel_right₀ _ hNeInProof]

theorem primesEqLog (w : Nat.Primes → PrImpl L) (hw : ∀ q : Nat.Primes, Over (w q) q) {y : L} (hy : y ≠ 0) :
    ∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, pMemIdeal (w q) q (g y) * Real.log q =
      Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  have hN : Algebra.norm ℚ y ≠ 0 := Algebra.norm_ne_zero_iff.2 hy
  have htermImpl : ∀ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, pMemIdeal (w q) q (g y) * Real.log q =
      (padicValRat q (Algebra.norm ℚ y) : ℝ) * Real.log (q : ℕ) := by
    intro q
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype, sumEqPadicValRat_2 (hw q) hy]
  have hfin : (Function.support fun q : Nat.Primes =>
      (padicValRat q (Algebra.norm ℚ y) : ℝ) * Real.log (q : ℕ)).Finite :=
    (IntegerPointTransfer.TsumEqFinsumMemDivisorsTheory.primesDistinct hN).subset fun q hq h => hq (by simp [h])
  have hsum := (IntegerPointTransfer.TsumEqFinsumMemDivisorsTheory.hasSumGtPadicValRat hN).tsum_eq
  rw [tsum_eq_finsum hfin] at hsum
  rw [finsum_congr htermImpl, hsum]

theorem logIdentity_211 (τ : L →+* ℂ) {y : L} (hy : y ≠ 0) :
    ∑ᶠ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g y)‖ = -Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  rw [finsum_eq_sum_of_fintype, Finset.sum_neg_distrib,
    ← Real.log_prod fun g _ => norm_ne_zero_iff.2 ((map_ne_zero τ).2 ((map_ne_zero g).2 hy)),
    ← norm_prod, ← map_prod, ← Algebra.norm_eq_prod_automorphisms, eq_ratCast, map_ratCast,
    Complex.norm_ratCast]

end TsumEqFinsumNormEqProdTheory

open TsumEqFinsumNormEqProdTheory in
theorem unfoldPrimesLog : NumberFieldIsGaloisCondition_13 := by
  intro L _ _ _ w τ y hw hy
  unfold primesLog_2
  simp only [id]
  rw [primesEqLog w hw hy, logIdentity_211 τ hy, add_neg_cancel, zero_div]

end Arithmetic.WittVectorMethod.NumberFieldSide
