module
public import P.EllipticGaloisImages.TorsionQExpansions.DetDetIdentityCondition
public import P.EllipticGaloisImages.TorsionQExpansions.PeriodPairNeZero
public import P.EllipticGaloisImages.TorsionQExpansions.PrimeZModCondition

@[expose] public section

namespace Corollaries.GenElimCondition

open UpperHalfPlane

theorem periodPairFieldSimp (hL : PeriodPairCondition) : PrimeZModCondition_4 := by
  intro p _ v τ
  rw [← hL τ]
  have hd := periodPairNeZero τ
  have hD : 1728 * periodPair_5 τ = periodPair_6 τ ^ 3 - periodPair_8 τ ^ 2 := by
    rw [periodPair_5]
    ring
  simp only [periodPair_2, periodPair_7]
  constructor
  · field_simp
    linear_combination (periodPair_6 τ ^ 2 * periodPairWeierstrassP p v τ ^ 2) * hD
  · field_simp
    linear_combination (periodPair_6 τ ^ 3 * periodPair_8 τ * periodPairWeierstrassP p v τ ^ 3) * hD

end Corollaries.GenElimCondition
