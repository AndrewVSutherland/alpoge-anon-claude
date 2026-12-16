module
public import P.EllipticGaloisImages.LargeImageFrames.ModularFormIdentity

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private theorem oneNeZeroEqPeriodPair (τ : ℍ) : periodPair_10 τ 1 one_ne_zero = periodPair_3 τ := by
  unfold periodPair_10 periodPair_3
  congr 1
  exact one_mul _

private theorem periodPairEqModularForm_5 (τ : ℍ) :
    periodPair_6 τ = (2 * (π : ℂ)) ^ 4 * ModularForm.E₄ τ := by
  rw [periodPair_6, ← oneNeZeroEqPeriodPair, modularFormIdentity]
  field_simp

private theorem periodPairEqModularForm_6 (τ : ℍ) :
    periodPair_8 τ = (2 * (π : ℂ)) ^ 6 * ModularForm.E₆ τ := by
  rw [periodPair_8, ← oneNeZeroEqPeriodPair, modularFormIdentity_2]
  field_simp

private theorem periodPairEqModularForm_4 (τ : ℍ) :
    periodPair_5 τ = (2 * (π : ℂ)) ^ 12 * ModularForm.discriminant τ := by
  rw [periodPair_5, periodPairEqModularForm_5, periodPairEqModularForm_6,
    ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

theorem powNeZeroMulNeZero : PeriodPairCondition := by
  intro τ
  have hπ : (2 * (π : ℂ)) ^ 12 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 pi_ne_zero))
  rw [periodPair_7, periodPairEqModularForm_4, periodPairEqModularForm_5, modularFormDiscriminant, mul_pow, ← pow_mul]
  exact mul_div_mul_left _ _ hπ

end Corollaries
