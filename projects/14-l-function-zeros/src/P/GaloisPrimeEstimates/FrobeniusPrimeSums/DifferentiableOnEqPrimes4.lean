module

public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.IsCyclotomicExtensionGalEquivZMod
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.DifferentiableOnEqPrimes
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.AtTopPos
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.CardIdealEqFinrank
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.ExistsDifferentiableOn

@[expose] public section

namespace ZeroFreeHalfPlane.EvalDistinctExpSymCondition

open NumberField

theorem differentiableOnEqPrimes_3 (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → WeightedPrimeSumBound (frobeniusWeight L) (identityFrobeniusPrimes L) δ)
    (c : L ≃ₐ[ℚ] L) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (frobeniusWeight L c p * Real.log p : ℂ) * (p : ℂ) ^ (-w) -
        1 / (Fintype.card (L ≃ₐ[ℚ] L) : ℂ) / (w - 1) := by
  refine existsDifferentiableOn fun δ hδ hLe_2 => ?_
  exact differentiableOnEqPrimes (primeConditionPrimeDiscr L) (finrankFinrankPos_21 L) hδ hLe_2.le
    (h δ hδ hLe_2) c

end ZeroFreeHalfPlane.EvalDistinctExpSymCondition
