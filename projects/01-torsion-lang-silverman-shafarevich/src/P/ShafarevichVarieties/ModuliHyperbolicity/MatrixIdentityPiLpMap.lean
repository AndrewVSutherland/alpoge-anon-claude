import P.ShafarevichVarieties.ModuliHyperbolicity.EuclideanSpaceLiouville
import P.ShafarevichVarieties.ModuliHyperbolicity.MvPolynomialEqSubtype

namespace SmoothHypersurfaces.Hodge
theorem matrixIdentityPiLpMap : BijectiveInlIdentityCondition → AddSubmonoidCoeffCondition → AddSubmonoidIsHomogeneousCondition_3 → AddSubmonoidMatrixCondition := fun polynomialMvPolynomial_3 sl matrixIdentity_5 _ _ r _ h _ _ _ _ _ _ _ _ =>
  MatrixSpanBoundCondition.mvPolynomialEqSubtype sl matrixIdentity_5 (fun Y i j => PiLp.norm_apply_le (inlIdentity Y) (i, j)) (fun Y Z => let ⟨a, b, c, d, _⟩ := (polynomialMvPolynomial_3 r).2 Y Z; ⟨a, b, c, d⟩) h
end SmoothHypersurfaces.Hodge
