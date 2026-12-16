module

public import P.EllipticGaloisImages.ModularPolynomials.OfComplex
public import P.EllipticGaloisImages.ModularPolynomials.Discriminant
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

noncomputable section

namespace UpperHalfPlaneMatrixGroupsTheory_2

def discriminantInProof_3 (m : ℕ) (τ : ℍ) : ℂ[X] :=
  ∏ x ∈ divisorsAntidiagonalBiUnion m, (X - C (discriminantInProof_2 (ofComplexInProof_2 x τ)))

end UpperHalfPlaneMatrixGroupsTheory_2
