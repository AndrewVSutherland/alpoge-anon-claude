module
public import P.DiophantineApplications.BoundedHeightCurvePoints.ArithmeticConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
open Polynomial

namespace ZModTotalDegreeCondition

lemma zModEqSupport (G : ℚ[X][X]) : zMod_33 G = ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support,
    MvPolynomial.C ((G.coeff i).coeff j) * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i := by
  unfold zMod_33
  rw [eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coe_eval₂RingHom, eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul]

lemma mvPolynomialLeAdd_16 (c : ℚ) (i j : ℕ) :
    (MvPolynomial.C c * MvPolynomial.X 0 ^ j * MvPolynomial.X (1 : Fin 2) ^ i).totalDegree ≤ i + j := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X_pow]
  omega

end ZModTotalDegreeCondition

open ZModTotalDegreeCondition in
theorem mvPolynomialTotalDegreeFinsetSum : ZModTotalDegreeCondition := by
  intro G r hG
  rw [zModEqSupport]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)
  refine (mvPolynomialLeAdd_16 _ i j).trans ?_
  by_contra h
  exact (mem_support_iff.mp hj) (hG i j (not_le.mp h))

end Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
