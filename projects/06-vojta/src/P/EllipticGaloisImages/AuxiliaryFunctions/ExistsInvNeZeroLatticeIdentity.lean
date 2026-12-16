module
public import P.EllipticGaloisImages.LargeImageFrames.ModularFormIdentity
public import P.EllipticGaloisImages.LatticeIsogenies.LatticeIdentity
public import P.EllipticGaloisImages.FrickeFunctions.ModularFormDistinct
public import P.EllipticGaloisImages.LargeImageFrames.ExistsOneNeZeroMemLattice

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem existsInvNeZeroLatticeIdentity {τ₁ τ₂ : ℍ} (h : modularFormDiscriminant τ₁ = modularFormDiscriminant τ₂) :
    ∃ g : SL(2, ℤ), g • τ₁ = τ₂ := by
  obtain ⟨μ, hμ, h₄, h₆⟩ := modularFormDistinct h
  have hν : μ⁻¹ ≠ 0 := inv_ne_zero hμ
  refine existsOneNeZeroMemLattice hν (latticeIdentity ?_ ?_)
  · rw [modularFormIdentity, modularFormIdentity, h₄]
    field_simp
  · rw [modularFormIdentity_2, modularFormIdentity_2, h₆]
    field_simp

end Corollaries
