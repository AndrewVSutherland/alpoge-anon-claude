module
public import P.EllipticGaloisImages.LargeImageFrames.LatticeIdentityLattice
public import P.EllipticGaloisImages.LargeImageFrames.NotWeierstrassCurve
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.NumberFieldWeierstrassCurveCondition

@[expose] public section

namespace Corollaries

theorem corollariesInProof_249 : NumberFieldWeierstrassCurveCondition_65 :=
  ⟨fun _ _ _ W _ hj ↦ latticeIdentityLattice W hj, notWeierstrassCurve⟩

end Corollaries
