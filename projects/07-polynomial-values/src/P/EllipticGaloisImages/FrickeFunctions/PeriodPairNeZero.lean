module
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition
public import P.EllipticGaloisImages.WeierstrassPFunction.LatticeDivTwoNotMemLattice

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

theorem periodPairNeZero_2 (hF : PeriodPairLatticeCondition) (τ : ℍ) : periodPair_5 τ ≠ 0 := by
  have h : periodPair_5 τ = corollariesInProof_11 (periodPair_3 τ) := by
    simp only [periodPair_5, periodPair_6, periodPair_8, corollariesInProof_11]
    ring
  rw [h]
  exact (latticeDivTwoNotMemLattice hF (periodPair_3 τ)).1

end Corollaries
