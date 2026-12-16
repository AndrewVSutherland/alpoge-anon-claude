import P.AbcPolynomialMethod.MonicCurveModels.PolynomialMvPolynomial

noncomputable section
namespace ExplicitBounds.CurveHeights.SmoothEtaleChart
open Arithmetic
open D Polynomial

variable {F : Type} [Field F]

private theorem chartEqMvPolynomial_2 (L : Type) [Field L] [Algebra F L] (u v : F) (x y z : L)
    (P : MvPolynomial (Fin 3) F) :
    ((chartImpl u v P).map (MvPolynomial.map (algebraMap F L))).eval₂ (MvPolynomial.eval ![x, z]) y =
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [chartImpl, MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, hp, MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp [chartImpl]

theorem valueEqAlgebraMap_3 (L : Type) [Field L] [Algebra F L] (G : MvPolynomial (Fin 3) F) (u v : F)
    (x y z : L) :
    valueImpl (lift L (existsMatrixFull G u v)) x y z = (algebraMap F L (MvPolynomial.eval ![u, 1, v] G))⁻¹ *
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] G := by
  unfold valueImpl lift existsMatrixFull
  rw [Polynomial.map_mul, Polynomial.eval₂_mul, chartEqMvPolynomial_2, Polynomial.map_C,
    Polynomial.eval₂_C, MvPolynomial.map_C, MvPolynomial.eval_C, map_inv₀]

end ExplicitBounds.CurveHeights.SmoothEtaleChart
