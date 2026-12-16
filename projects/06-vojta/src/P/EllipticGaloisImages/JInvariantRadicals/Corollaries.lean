module
public import P.EllipticGaloisImages.JInvariantRadicals.ZModIdentity
public import P.EllipticGaloisImages.JInvariantRadicals.ZModIdentity2

@[expose] public section

namespace Corollaries

theorem corollariesInProof_39 : PrimeMatrixCondition_3 := by
  intro p _
  exact ⟨zModIdentity_120, fun ψ hψ X => zModIdentity_173 hψ X⟩

end Corollaries
