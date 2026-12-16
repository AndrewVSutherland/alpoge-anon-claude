module
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.CorollariesCondition
public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition2

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

open scoped Classical in
noncomputable def toAffinePoint_3 (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) :
    W.toAffine.Point :=
  if h : z ∉ L.lattice ∧ W.toAffine.Nonsingular (weierstrassPInProof W L z) (derivWeierstrassPWeierstrassP W L z) then
    .some _ _ h.2
  else 0

noncomputable def toAffinePoint_16 {K K' : Type} [Field K] [Field K'] (f : K →+* K')
    {W : WeierstrassCurve K} : W.toAffine.Point → (W.map f).toAffine.Point
  | 0 => 0
  | .some x y h => .some (f x) (f y) ((W.toAffine.map_nonsingular f.injective x y).2 h)

end Corollaries
