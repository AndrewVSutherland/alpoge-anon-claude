module
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition
public import P.EllipticGaloisImages.ModularPolynomials.HasSumIdentity

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem modularFormModularFormClass : CorollariesCondition_7 := by
  obtain ⟨c, hc0, -, hc⟩ := ModularForm.hasSumIdentity
  refine ⟨c, hc0, ?_, fun τ => ?_⟩
  · exact ((ModularFormClass.holo ModularForm.E₄).pow 3).div CuspForm.discriminant.holo'
      ModularForm.discriminant_ne_zero
  · simpa [pow_one, modularFormDiscriminant, ModularForm.discriminantInProof_2] using hc τ

end Corollaries
