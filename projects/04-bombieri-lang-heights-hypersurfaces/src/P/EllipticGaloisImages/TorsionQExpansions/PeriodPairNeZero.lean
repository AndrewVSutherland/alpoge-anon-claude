module
public import P.EllipticGaloisImages.TorsionQExpansions.PowerSeries2
public import P.EllipticGaloisImages.LargeImageFrames.ModularFormIdentity

@[expose] public section

namespace Corollaries

open UpperHalfPlane Complex Real

theorem periodPairEqOneNeZero (τ : ℍ) : periodPair_3 τ = periodPair_10 τ 1 one_ne_zero := by
  simp [periodPair_3, periodPair_10]

theorem periodPairEqModularForm_2 (τ : ℍ) : periodPair_6 τ = (2 * (π : ℂ)) ^ 4 * ModularForm.E₄ τ := by
  rw [periodPair_6, periodPairEqOneNeZero, modularFormIdentity]
  ring

theorem periodPairEqModularForm_3 (τ : ℍ) : periodPair_8 τ = (2 * (π : ℂ)) ^ 6 * ModularForm.E₆ τ := by
  rw [periodPair_8, periodPairEqOneNeZero, modularFormIdentity_2]
  ring

theorem periodPairEqModularForm (τ : ℍ) :
    periodPair_5 τ = (2 * (π : ℂ)) ^ 12 * ModularForm.discriminant τ := by
  rw [periodPair_5, periodPairEqModularForm_2, periodPairEqModularForm_3, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

theorem periodPairNeZero (τ : ℍ) : periodPair_5 τ ≠ 0 := by
  rw [periodPairEqModularForm]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 pi_ne_zero)))
    (ModularForm.discriminant_ne_zero τ)

end Corollaries
