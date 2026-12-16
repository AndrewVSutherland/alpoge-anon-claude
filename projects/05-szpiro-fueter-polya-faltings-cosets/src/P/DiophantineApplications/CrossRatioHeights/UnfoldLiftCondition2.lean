module
public import P.DiophantineApplications.CrossRatioHeights.ArithmeticConditionCondition

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

namespace MatrixMulVecCondition_3

variable {F : Type} [Field F] {δ : ℕ}

theorem liftEqMatrix {f g : MvPolynomialIsHomogeneousAlgebraic_2 F δ} {M : GL (Fin 2) F} (h : f.ClosedConditionDimCondition_2 g M) (x : Fin 2 → F) (n : ℕ) :
    g.lift^[n] ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) = (M : Matrix (Fin 2) (Fin 2) F).mulVec (f.lift^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h]

theorem mulVecEqDet (A : Matrix (Fin 2) (Fin 2) F) (u v : Fin 2 → F) :
    mLeLog (A.mulVec u) (A.mulVec v) = A.det * mLeLog u v := by
  simp only [mLeLog, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

theorem matrixIff_48 (M : GL (Fin 2) F) (x : Fin 2 → F) :
    (M : Matrix (Fin 2) (Fin 2) F).mulVec x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have := congrArg (((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).mulVec) hx
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  · rintro rfl
    exact Matrix.mulVec_zero _

theorem matrixNeZero_4 (M : GL (Fin 2) F) : (M : Matrix (Fin 2) (Fin 2) F).det ≠ 0 :=
  (Matrix.isUnit_det_of_invertible _).ne_zero

end MatrixMulVecCondition_3

open MatrixMulVecCondition_3 in
theorem unfoldLiftCondition : MatrixMulVecCondition_3 := by
  intro F _ δ f g M h x
  unfold MvPolynomialIsHomogeneousAlgebraic_2.LiftCondition_2
  simp only [liftEqMatrix h, mulVecEqDet, mul_eq_zero, matrixNeZero_4 M, false_or, ne_eq,
    matrixIff_48]

end Arithmetic.PreperiodicPoints
