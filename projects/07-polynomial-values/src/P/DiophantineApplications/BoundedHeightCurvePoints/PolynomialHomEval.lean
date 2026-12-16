module
public import P.DiophantineApplications.BoundedHeightCurvePoints.ArithmeticConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
open Polynomial

namespace MvPolynomialAevalCondition_33

theorem mvPolynomialEqEval_37 {S : Type} [CommRing S] [Algebra ℚ S] (s t : S) :
    (MvPolynomial.aeval ![s, t]).toRingHom.comp (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) =
      eval₂RingHom (algebraMap ℚ S) s := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp
  · simp

end MvPolynomialAevalCondition_33

theorem polynomialHomEval : MvPolynomialAevalCondition_33 := by
  intro S _ _ G s t
  have h := Polynomial.hom_eval₂ G (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.aeval ![s, t]).toRingHom (MvPolynomial.X 1)
  rw [MvPolynomialAevalCondition_33.mvPolynomialEqEval_37] at h
  simpa [zMod_33] using h

end Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
