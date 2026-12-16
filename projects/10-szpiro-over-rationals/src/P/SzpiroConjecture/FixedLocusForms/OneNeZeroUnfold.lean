module
public import P.SzpiroConjecture.FixedLocusForms.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma powIdentity_1137 (x : ℤ) (p : ℕ) :
    ∃ k : ℕ, (if (p : ℤ) ∣ x then p ^ 2 else p) = p ^ k := by
  split_ifs
  · exact ⟨2, rfl⟩
  · exact ⟨1, (pow_one p).symm⟩

theorem oneNeZeroUnfold : CorollariesCondition_158 := by
  intro hCoeffInProof_11 ihxInProof argumentInProof_33 W M f a _ hE hf
  obtain ⟨-, ha1Impl, hrec⟩ := hE
  have hOneBound_43 : a 1 ≠ 0 := by rw [ha1Impl]; exact one_ne_zero
  unfold corollariesInProof_3 natAbsPrimeFactors
  refine Finset.prod_dvd_of_isRelPrime ?_ ?_
  · intro p hp q hq hpq
    obtain ⟨k, hk⟩ := powIdentity_1137 W.c₄ p
    obtain ⟨l, hl⟩ := powIdentity_1137 W.c₄ q
    simp only [Function.onFun]
    rw [hk, hl, ← Nat.coprime_iff_isRelPrime]
    exact Nat.coprime_pow_primes k l (Nat.mem_primeFactors.1 hp).1 (Nat.mem_primeFactors.1 hq).1 hpq
  · intro p hp
    obtain ⟨hpp, integerInProof_22, -⟩ := Nat.mem_primeFactors.1 hp
    have hdvd : (p : ℤ) ∣ W.Δ := Int.natCast_dvd.2 integerInProof_22
    have hstepImpl : ∀ n, a (p * n) = cardZMod W p * a n := by
      intro n
      simp [hrec p n hpp, corollariesInProof_16, hdvd]
    have htrImpl := (hCoeffInProof_11 W p hpp).2 hdvd
    split_ifs with hc
    · simp only [hc, ↓reduceIte] at htrImpl
      have h0 : cardZMod W p = 0 := (pow_eq_zero_iff two_ne_zero).1 htrImpl
      exact argumentInProof_33 M p f a hpp hf hOneBound_43 fun n => by rw [hstepImpl, h0, zero_mul]
    · exact ihxInProof M p f a (cardZMod W p) hpp hf hOneBound_43 hstepImpl

end Corollaries
