module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition2

@[expose] public section

namespace Corollaries

open WeierstrassCurve

theorem weierstrassPSubNeZero : CorollariesCondition_489 := by
  intro hP hD W L z w hz hw hNeInProof
  have hx : weierstrassPInProof W L z ≠ weierstrassPInProof W L w := by simpa [weierstrassPInProof] using hNeInProof
  have hsub : L.weierstrassP z - L.weierstrassP w ≠ 0 := sub_ne_zero.2 hNeInProof
  have equationInProof : W.toAffine.slope (weierstrassPInProof W L z) (weierstrassPInProof W L w) (derivWeierstrassPWeierstrassP W L z)
      (derivWeierstrassPWeierstrassP W L w) = (derivWeierstrassPWeierstrassP_2 L z w - W.a₁) / 2 := by
    have hdx : weierstrassPInProof W L z - weierstrassPInProof W L w = L.weierstrassP z - L.weierstrassP w := by
      simp only [weierstrassPInProof]
      ring
    have hdy : derivWeierstrassPWeierstrassP W L z - derivWeierstrassPWeierstrassP W L w = (L.derivWeierstrassP z - L.derivWeierstrassP w -
        W.a₁ * (L.weierstrassP z - L.weierstrassP w)) / 2 := by
      simp only [derivWeierstrassPWeierstrassP, weierstrassPInProof]
      ring
    rw [Affine.slope_of_X_ne hx, derivWeierstrassPWeierstrassP_2, hdx, hdy]
    field_simp
  rw [equationInProof]
  constructor
  · simp only [weierstrassPInProof, Affine.addX, hP L z w hz hw hNeInProof, b₂]
    ring
  · simp only [weierstrassPInProof, derivWeierstrassPWeierstrassP, Affine.addY, Affine.negY, Affine.negAddY, Affine.addX,
      hD L z w hz hw hNeInProof, hP L z w hz hw hNeInProof, b₂]
    ring

end Corollaries
