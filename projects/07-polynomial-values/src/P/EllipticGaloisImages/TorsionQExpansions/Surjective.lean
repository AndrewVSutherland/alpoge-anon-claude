module
public import P.EllipticGaloisImages.FrickeFunctions.Surjective
public import P.EllipticGaloisImages.AuxiliaryFunctions.ExistsInvNeZeroLatticeIdentity

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem surjectiveInProof : CorollariesCondition := by
  refine ⟨surjectiveInProof_14, fun τ₁ τ₂ => ⟨existsInvNeZeroLatticeIdentity, ?_⟩⟩
  rintro ⟨g, rfl⟩
  exact (modularFormDenomEq g τ₁).symm

end Corollaries
