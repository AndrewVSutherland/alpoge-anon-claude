module
public import P.EllipticGaloisImages.WeierstrassAffinePoints.HinnerLeOrGt
public import P.EllipticGaloisImages.WeierstrassAffinePoints.PosSqrtPos
public import P.EllipticGaloisImages.WeierstrassAffinePoints.UnfoldMaxIdentity
public import P.EllipticGaloisImages.WeierstrassAffinePoints.DepGtToAffine
public import P.EllipticGaloisImages.WeierstrassAffinePoints.SubmoduleZModHP
public import P.EllipticGaloisImages.WeierstrassAffinePoints.PosSqrtLeOne
public import P.EllipticGaloisImages.WeierstrassAffinePoints.SqrtPosTransLe
public import P.EllipticGaloisImages.WeierstrassAffinePoints.H1AddCircle
public import P.EllipticGaloisImages.WeierstrassAffinePoints.FIdentityHclosed
public import P.EllipticGaloisImages.WeierstrassAffinePoints.AbsNormAsIdeal
public import P.EllipticGaloisImages.WeierstrassAffinePoints.MaxXRep
public import P.EllipticGaloisImages.WeierstrassAffinePoints.IsAlgClosedExistsPowNatEq
public import P.EllipticGaloisImages.WeierstrassAffinePoints.HprodIco
public import P.EllipticGaloisImages.WeierstrassAffinePoints.AddEquivOfBijective
public import P.EllipticGaloisImages.WeierstrassAffinePoints.OfIdAlgebraicClosure
public import P.EllipticGaloisImages.WeierstrassAffinePoints.TwoCubicBaseChange

@[expose] public section

namespace Corollaries



theorem corollariesInProof_365 : AbsoluteValueWeierstrassCurve :=
  hinnerLeOrGt (posSqrtPos submoduleZModHP)
    (unfoldMaxIdentity_2 submoduleZModHP) (depGtToAffine submoduleZModHP)

theorem corollariesInProof_488 : AbsoluteValueWeierstrassCurve_3 :=
  posSqrtLeOne corollariesInProof_365 (sqrtPosTransLe h1AddCircle)

theorem maxXRepHprodIco_2 : NumberFieldWeierstrassCurveCondition_6 :=
  ofIdAlgebraicClosure twoCubicBaseChange
    (fIdentityHclosed absNormAsIdeal maxXRep
      (isAlgClosedExistsPowNatEq (hprodIco addEquivOfBijective)
        corollariesInProof_488 maxXRep))

end Corollaries
