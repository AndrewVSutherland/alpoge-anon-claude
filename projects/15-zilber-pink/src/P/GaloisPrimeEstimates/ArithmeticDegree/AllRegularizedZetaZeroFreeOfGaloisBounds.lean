module

public import P.GaloisPrimeEstimates.ArithmeticDegree.Ideal
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.ZeroFreeRegularizedZetaOfFrobeniusWeightBounds

@[expose] public section

namespace ZeroFreeHalfPlane

open NumberField

theorem all_regularizedZeta_zeroFree_of_galois_bounds
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      WeightedPrimeSumBound (frobeniusWeight L) (identityFrobeniusPrimes L) δ) :
    AllRegularizedZetaZeroFreeRightOfHalf := by
  intro K _ _
  obtain ⟨L, _, _, _, K', ⟨e⟩⟩ := finiteDimensionalMembership_3 K
  have hK' := zeroFree_regularizedZeta_of_frobeniusWeightBounds L K' (h L)
  unfold HasZeroFreeRegularizedZetaContinuation at hK' ⊢
  rwa [dedekindZetaIdentity_2 e]

end ZeroFreeHalfPlane
