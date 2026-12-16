module

public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.FrobeniusWeight
public import P.ArtinLFunctions.ArtinLSeriesFactorization.Prime
public import P.ArtinLFunctions.ArtinLSeriesFactorization.LogAbsNorm
public import P.ArtinLFunctions.ArtinLSeriesFactorization.PrimesIdeal

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology NumberField


theorem differentiableOnEqExp_2 (K : Type*) [Field K] [NumberField K] :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      dedekindZeta K w =
        Complex.exp (∑' p : Nat.Primes, (countPrimeIdealsOfNorm K p : ℂ) * (p : ℂ) ^ (-w) + h w) := by
  refine ⟨fun w ↦ ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, logAbsNorm K P.1 w,
    differentiableOnStrictBound_2 K, fun w hw ↦ ?_⟩
  rw [← expEqDedekindZeta_2 K hw, ← idealEqPrimes K hw,
    ← (summableNeBot K hw).tsum_add (summableNeBot_2 K (by linarith))]
  congr 1
  refine tsum_congr fun P ↦ ?_
  simp only [logAbsNorm, absNormPrime]
  ring

end ZeroFreeHalfPlane
