module
public import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement Real

theorem logBound_259 {N d : ℕ} (hN : N ≠ 0)
    (h : ∀ l : ℕ, l.Prime → padicValNat l N ≤ d * (1 + padicValNat l d.factorial)) :
    log N ≤ d * log (naturalRadical N) + (d : ℝ) ^ 2 * log d := by
  have hradImpl : naturalRadical N ≠ 0 := by
    unfold naturalRadical
    exact Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hfac : d.factorial ≠ 0 := d.factorial_ne_zero
  have hM : naturalRadical N ^ d * d.factorial ^ d ≠ 0 := mul_ne_zero (pow_ne_zero _ hradImpl) (pow_ne_zero _ hfac)
  have hdvd : N ∣ naturalRadical N ^ d * d.factorial ^ d := by
    rw [← Nat.factorization_prime_le_iff_dvd hN hM]
    intro l hl
    by_cases hGLeLamIdentity : l ∣ N
    · have hNaturalRadicalIdentity_2 : l ∣ naturalRadical N :=
        Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hl, hGLeLamIdentity, hN⟩)
      have h1 : 1 ≤ (naturalRadical N).factorization l :=
        (hl.dvd_iff_one_le_factorization hradImpl).mp hNaturalRadicalIdentity_2
      rw [Nat.factorization_mul (pow_ne_zero _ hradImpl) (pow_ne_zero _ hfac), Nat.factorization_pow,
        Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, Nat.factorization_def N hl, Nat.factorization_def d.factorial hl]
      calc padicValNat l N ≤ d * (1 + padicValNat l d.factorial) := h l hl
        _ ≤ d * (naturalRadical N).factorization l + d * padicValNat l d.factorial := by nlinarith
    · rw [Nat.factorization_eq_zero_of_not_dvd hGLeLamIdentity]
      exact Nat.zero_le _
  have hle : N ≤ naturalRadical N ^ d * d.factorial ^ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hdvd
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hNatAbsIdentity_3 : (0 : ℝ) < naturalRadical N := by exact_mod_cast Nat.pos_of_ne_zero hradImpl
  have hfacInProof : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hLogEqBy_151 : log (d.factorial : ℝ) ≤ d * log d := by
    rw [← Real.log_pow]
    apply Real.log_le_log hfacInProof
    exact_mod_cast Nat.factorial_le_pow d
  calc log N ≤ log ((naturalRadical N : ℝ) ^ d * (d.factorial : ℝ) ^ d) := by
        apply Real.log_le_log hNpos
        exact_mod_cast hle
    _ = d * log (naturalRadical N) + d * log d.factorial := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    _ ≤ d * log (naturalRadical N) + d * (d * log d) := by gcongr
    _ = d * log (naturalRadical N) + (d : ℝ) ^ 2 * log d := by ring

end Corollaries.LargeModPImage
