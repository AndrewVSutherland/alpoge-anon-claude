module

public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.DifferentiableOnEqPrimes2
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.PrimeDiscrIdentity
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.SumEqZero
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.Prime

@[expose] public section

namespace ZeroFreeHalfPlane.EvalDistinctExpSymCondition

open NumberField

theorem differentiableOnEqPrimes_4 (hB : NumberFieldIsGaloisCondition_14) {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      G w = ∑' p : Nat.Primes, (χ (p : ℕ) * (Real.log p : ℂ)) * (p : ℂ) ^ (-w) := by
  obtain ⟨G, hG, hGeq⟩ := differentiableOnEqPrimes_5 (CyclotomicField N ℚ)
    (hB (CyclotomicField N ℚ)) (isCyclotomicExtensionGalEquivZMod N χ)
  set f₁ : ℕ → ℂ := fun n =>
    (∑ c, isCyclotomicExtensionGalEquivZMod N χ c * (frobeniusWeight (CyclotomicField N ℚ) c n : ℂ)) * (Real.log n : ℂ)
    with hf₁
  set f₂ : ℕ → ℂ := fun n => χ n * (Real.log n : ℂ) with hf₂
  set g : ℕ → ℂ := fun n => f₁ n - f₂ n with hg
  set D : ℤ := discr (CyclotomicField N ℚ) with hD
  have hNNRealIdentity : 0 < D.natAbs := Int.natAbs_pos.mpr (discr_ne_zero _)
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set S : Finset ℕ := Finset.range (N + D.natAbs + 1) with hS
  have hvan : ∀ n ∉ S, n.Prime → g n = 0 := by
    intro n hn hp
    have hlt : N + D.natAbs + 1 ≤ n := by simpa [hS] using hn
    have coprimeCard : ¬ n ∣ N := fun h => by have := Nat.le_of_dvd hNpos h; omega
    have hpD : ¬ (n : ℤ) ∣ D := fun h => by
      have := Nat.le_of_dvd hNNRealIdentity (Int.natCast_dvd.mp h); omega
    simp only [hg, hf₁, hf₂]
    rw [primeDiscrIdentity_2 N χ hp coprimeCard hpD, sub_self]
  have hdiff := differentiableLSeries hvan
  refine ⟨fun w => G w - LSeries (ZeroFreeHalfPlane.primeInProof_8 g) w, hG.sub hdiff.differentiableOn, ?_⟩
  intro w hw
  have hMaxCard : LSeriesSummable (ZeroFreeHalfPlane.primeInProof_8 f₂) w := by
    have h := ZeroFreeHalfPlane.lSeriesSummableLogMul (g := fun n => χ n) (C := 1)
      (fun n _ => DirichletCharacter.norm_le_one χ n) hw
    convert h using 1
    funext n
    simp only [LSeries.logMul, ZeroFreeHalfPlane.primeInProof_8, hf₂]
    split_ifs
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
      ring
    · simp
  have hPlaceEqFinsumNonneg : LSeriesSummable (ZeroFreeHalfPlane.primeInProof_8 g) w := by
    refine summable_of_ne_finset_zero (s := S) fun n hn => ?_
    simp [LSeries.term, ZeroFreeHalfPlane.primeEqZero_2 hvan hn]
  have hsplit : ZeroFreeHalfPlane.primeInProof_8 f₁ = ZeroFreeHalfPlane.primeInProof_8 f₂ + ZeroFreeHalfPlane.primeInProof_8 g := by
    funext n
    simp only [ZeroFreeHalfPlane.primeInProof_8, Pi.add_apply, hg]
    split_ifs <;> ring
  have h₁ := ZeroFreeHalfPlane.primesEqLSeries f₁ w
  have h₂ := ZeroFreeHalfPlane.primesEqLSeries f₂ w
  simp only [hf₁] at h₁
  simp only [hf₂] at h₂
  show G w - LSeries (ZeroFreeHalfPlane.primeInProof_8 g) w = _
  rw [hGeq w hw, sumEqZero_20 hχ, zero_div, zero_div, sub_zero, h₁, h₂, hsplit,
    LSeries_add hMaxCard hPlaceEqFinsumNonneg]
  ring

end ZeroFreeHalfPlane.EvalDistinctExpSymCondition
