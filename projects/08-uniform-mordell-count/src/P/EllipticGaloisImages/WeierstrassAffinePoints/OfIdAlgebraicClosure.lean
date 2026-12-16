module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition

@[expose] public section

namespace Corollaries

open WeierstrassCurve

theorem ofIdAlgebraicClosure : CorollariesCondition_362 := by
  classical
  intro hzInProof_2 skelInProof_9 L _ _ W p T hΔ hp hp3 hT
  let f := Algebra.ofId L (AlgebraicClosure L)
  have hT' : addOrderOf (Affine.Point.map (W' := W) f T) = p :=
    (addOrderOf_injective _ (Affine.Point.map_injective (W' := W) f) T).trans hT
  exact skelInProof_9 L W p _ (icoTwoCubic W p T) hΔ hp hp3 hT' (hzInProof_2 L L _ W f p T).symm

end Corollaries
