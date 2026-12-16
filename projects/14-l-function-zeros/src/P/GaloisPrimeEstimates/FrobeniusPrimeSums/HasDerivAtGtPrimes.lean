module

public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.Prime

@[expose] public section

namespace ZeroFreeHalfPlane.EvalDistinctExpSymCondition

theorem hasDerivAtGtPrimes {a : ℕ → ℂ} {C : ℝ} (hC : ∀ n, n.Prime → ‖a n‖ ≤ C) {w : ℂ}
    (hw : 1 < w.re) :
    HasDerivAt (fun z : ℂ => ∑' p : Nat.Primes, a p * (p : ℂ) ^ (-z))
      (-∑' p : Nat.Primes, (a p * (Real.log p : ℂ)) * (p : ℂ) ^ (-w)) w := by
  have hf : (fun z : ℂ => ∑' p : Nat.Primes, a p * (p : ℂ) ^ (-z)) = LSeries (primeInProof_8 a) := by
    funext z
    exact primesEqLSeries a z
  have hg : ∑' p : Nat.Primes, (a p * (Real.log p : ℂ)) * (p : ℂ) ^ (-w) =
      LSeries (primeInProof_8 fun n => a n * (Real.log n : ℂ)) w :=
    primesEqLSeries (fun n => a n * (Real.log n : ℂ)) w
  have hl : LSeries.logMul (primeInProof_8 a) = primeInProof_8 fun n => a n * (Real.log n : ℂ) := by
    funext n
    simp only [LSeries.logMul, primeInProof_8]
    split_ifs
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
      ring
    · simp
  have hab : LSeries.abscissaOfAbsConv (primeInProof_8 a) < w.re :=
    (abscissaOfAbsConvLeOne hC).trans_lt (by exact_mod_cast hw)
  rw [hf, hg, ← hl]
  exact LSeries_hasDerivAt hab

end ZeroFreeHalfPlane.EvalDistinctExpSymCondition
