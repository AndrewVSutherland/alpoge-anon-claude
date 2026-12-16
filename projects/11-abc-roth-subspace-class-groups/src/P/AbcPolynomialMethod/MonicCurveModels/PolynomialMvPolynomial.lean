import P.AbcPolynomialMethod.MonicCurveModels.NumberFieldMvPolynomialCondition

noncomputable section
namespace ExplicitBounds.CurveHeights.SmoothEtaleChart
open Arithmetic
open D Polynomial

variable {F : Type} [Field F]

def chartImpl (u v : F) : MvPolynomial (Fin 3) F →ₐ[F] (subringInProof_4 F)[X] :=
  MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0) + Polynomial.C
      (MvPolynomial.C u) * Polynomial.X,
    Polynomial.X, Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X]

def existsMatrixFull (G : MvPolynomial (Fin 3) F) (u v : F) : (subringInProof_4 F)[X] :=
  Polynomial.C (MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G)⁻¹) * chartImpl u v G

def valueImpl {L : Type} [Field L] (H : (subringInProof_4 L)[X]) (x y z : L) : L :=
  H.eval₂ (MvPolynomial.eval ![x, z]) y

def lift (L : Type) [Field L] [Algebra F L] (H : (subringInProof_4 F)[X]) : (subringInProof_4 L)[X] :=
  H.map (MvPolynomial.map (algebraMap F L))

end ExplicitBounds.CurveHeights.SmoothEtaleChart
