module
public import P.DiophantineApplications.BoundedHeightCurvePoints.ShiftConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
open Polynomial

namespace ShiftCondition_3

def toAffineEquation_2 {R : Type*} [CommRing R] (a b : R) : R[X][X] ≃+* R[X][X] :=
  (mapEquiv (algEquivAevalXAddC a).toRingEquiv).trans (algEquivAevalXAddC (C b)).toRingEquiv

theorem compRingHomIdentity {R : Type*} [CommRing R] (a b : R) (G : R[X][X]) :
    toAffineEquation_2 a b G = (G.map (compRingHom (X + C a))).comp (X + C (C b)) := by
  have h : ((algEquivAevalXAddC a).toRingEquiv : R[X] →+* R[X]) = compRingHom (X + C a) := by
    refine RingHom.ext fun p => ?_
    simp [algEquivAevalXAddC_apply, comp_eq_aeval]
  simp [toAffineEquation_2, mapEquiv_apply, h, algEquivAevalXAddC_apply, comp_eq_aeval]

theorem mapRingHomEqCompRingHom (a : ℚ) :
    (mapRingHom (algebraMap ℚ ℂ)).comp (compRingHom (X + C a)) =
      (compRingHom (X + C (algebraMap ℚ ℂ a))).comp (mapRingHom (algebraMap ℚ ℂ)) := by
  refine RingHom.ext fun p => ?_
  simp [map_comp]

theorem shiftEqAlgebraMap (G : ℚ[X][X]) (a b : ℚ) :
    (shift G a b).map (mapRingHom (algebraMap ℚ ℂ)) =
      toAffineEquation_2 (algebraMap ℚ ℂ a) (algebraMap ℚ ℂ b) (G.map (mapRingHom (algebraMap ℚ ℂ))) := by
  rw [compRingHomIdentity, shift, map_comp, map_map, mapRingHomEqCompRingHom, ← map_map]
  simp

end ShiftCondition_3

open ShiftCondition_3 in
theorem unfoldMulEquiv : ShiftCondition_3 := by
  intro G a b hG
  unfold IrreducibleMapRingHomCondition at hG ⊢
  rw [shiftEqAlgebraMap]
  exact (MulEquiv.irreducible_iff (toAffineEquation_2 (algebraMap ℚ ℂ a) (algebraMap ℚ ℂ b))).2 hG

end Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
