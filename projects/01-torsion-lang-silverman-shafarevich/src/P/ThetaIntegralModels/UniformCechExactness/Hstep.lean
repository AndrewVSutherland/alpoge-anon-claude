module
public import P.ThetaIntegralModels.UniformCechExactness.ArithmeticAbelianHeightsCondition

public section

noncomputable section

universe u

namespace Arithmetic.AbelianHeights.UniformCechExactness

open MvPolynomial

private structure MatMatrixMvPolynomialMatData (ι B : Type u) [CommRing B] where
  mvPolynomialIffEval : ℕ
  detNeZero_2 : ℕ
  finiteIndexInProof_9 : Fin mvPolynomialIffEval → ℤ
  finiteIndexInProof_10 : Fin detNeZero_2 → ℤ
  mat : Matrix (Fin mvPolynomialIffEval) (Fin detNeZero_2) (MvPolynomial ι B)
  isHomogeneous : ∀ k l, mat k l ≠ 0 →
    ∃ n : ℕ, (n : ℤ) = finiteIndexInProof_10 l - finiteIndexInProof_9 k ∧ (mat k l).IsHomogeneous n

namespace MatMatrixMvPolynomialMatData

variable {ι B : Type u} [Fintype ι] [CommRing B] [IsNoetherianRing B]

private def matIsHomogeneous_2 (hS : IsNoetherianRingMatrixCondition.{u}) (M : MatMatrixMvPolynomialMatData ι B) : ℕ :=
  (hS ι B M.mvPolynomialIffEval M.detNeZero_2 M.mat M.finiteIndexInProof_9 M.finiteIndexInProof_10 M.isHomogeneous).choose

private theorem mulVecEqV (hS : IsNoetherianRingMatrixCondition.{u}) (M : MatMatrixMvPolynomialMatData ι B) :
    ∃ (algebraMapIdentity_3 : Fin (M.matIsHomogeneous_2 hS) → ℤ) (D' : Matrix (Fin M.detNeZero_2) (Fin (M.matIsHomogeneous_2 hS)) _),
      (∀ k l, D' k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = algebraMapIdentity_3 l - M.finiteIndexInProof_10 k ∧ (D' k l).IsHomogeneous n) ∧
      M.mat * D' = 0 ∧ ∀ v, M.mat.mulVec v = 0 → ∃ u, D'.mulVec u = v :=
  (hS ι B M.mvPolynomialIffEval M.detNeZero_2 M.mat M.finiteIndexInProof_9 M.finiteIndexInProof_10 M.isHomogeneous).choose_spec

private def isHomogeneousInProof_62 (hS : IsNoetherianRingMatrixCondition.{u}) (M : MatMatrixMvPolynomialMatData ι B) :
    Fin (M.matIsHomogeneous_2 hS) → ℤ :=
  (M.mulVecEqV hS).choose

private def matrixMvPolynomial_39 (hS : IsNoetherianRingMatrixCondition.{u}) (M : MatMatrixMvPolynomialMatData ι B) :
    Matrix (Fin M.detNeZero_2) (Fin (M.matIsHomogeneous_2 hS)) (MvPolynomial ι B) :=
  (M.mulVecEqV hS).choose_spec.choose

private theorem mulVecEqV_2 (hS : IsNoetherianRingMatrixCondition.{u}) (M : MatMatrixMvPolynomialMatData ι B) :
    (∀ k l, M.matrixMvPolynomial_39 hS k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = M.isHomogeneousInProof_62 hS l - M.finiteIndexInProof_10 k ∧
      (M.matrixMvPolynomial_39 hS k l).IsHomogeneous n) ∧
    M.mat * M.matrixMvPolynomial_39 hS = 0 ∧ ∀ v, M.mat.mulVec v = 0 → ∃ u, (M.matrixMvPolynomial_39 hS).mulVec u = v :=
  (M.mulVecEqV hS).choose_spec.choose_spec

private def matIsHomogeneous (hS : IsNoetherianRingMatrixCondition.{u}) (M : MatMatrixMvPolynomialMatData ι B) :
    MatMatrixMvPolynomialMatData ι B where
  mvPolynomialIffEval := M.detNeZero_2
  detNeZero_2 := M.matIsHomogeneous_2 hS
  finiteIndexInProof_9 := M.finiteIndexInProof_10
  finiteIndexInProof_10 := M.isHomogeneousInProof_62 hS
  mat := M.matrixMvPolynomial_39 hS
  isHomogeneous := (M.mulVecEqV_2 hS).1

private def hstepInProof (hS : IsNoetherianRingMatrixCondition.{u}) (M : MatMatrixMvPolynomialMatData ι B) :
    ℕ → MatMatrixMvPolynomialMatData ι B
  | 0 => M
  | j + 1 => (M.hstepInProof hS j).matIsHomogeneous hS

private def toAffinePoint_29 (hS : IsNoetherianRingMatrixCondition.{u}) (M : MatMatrixMvPolynomialMatData ι B) :
    RankTwistDiffVertexData ι B where
  rank j := (M.hstepInProof hS j).mvPolynomialIffEval
  twist j := (M.hstepInProof hS j).finiteIndexInProof_9
  diff j := (M.hstepInProof hS j).mat
  homogeneous j := (M.hstepInProof hS j).isHomogeneous
  diff_mul_diff j := ((M.hstepInProof hS j).mulVecEqV_2 hS).2.1

end MatMatrixMvPolynomialMatData

theorem hstepInProof_2 : ArithmeticAbelianHeightsCondition_346.{u} := by
  intro hS ι B _ _ _ a b D ta tb hD
  let M : MatMatrixMvPolynomialMatData ι B := ⟨a, b, ta, tb, D, hD⟩
  refine ⟨M.toAffinePoint_29 hS, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro j _ _ _ v _ hvImpl
  exact ((M.hstepInProof hS j).mulVecEqV_2 hS).2.2 v hvImpl

end Arithmetic.AbelianHeights.UniformCechExactness
