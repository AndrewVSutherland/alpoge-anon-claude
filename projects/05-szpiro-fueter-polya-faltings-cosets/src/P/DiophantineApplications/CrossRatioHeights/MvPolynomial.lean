module
public import P.DiophantineApplications.CrossRatioHeights.ArithmeticConditionCondition

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open MvPolynomial

namespace ArithmeticCondition_242

variable {F : Type} [Field F]

def mvPolynomialInProof_60 (B : Matrix (Fin 2) (Fin 2) F) (i : Fin 2) : MvPolynomial (Fin 2) F :=
  ∑ k, C (B i k) * X k

theorem mvPolynomialIsHomogeneous_36 (B : Matrix (Fin 2) (Fin 2) F) (i : Fin 2) :
    (mvPolynomialInProof_60 B i).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ _ fun k _ => ?_
  simpa using (isHomogeneous_C (Fin 2) (B i k)).mul (isHomogeneous_X F k)

theorem mvPolynomialEqAeval_10 {R : Type} [CommRing R] [Algebra F R] (B : Matrix (Fin 2) (Fin 2) F)
    (x : Fin 2 → R) (i : Fin 2) :
    aeval x (mvPolynomialInProof_60 B i) = ((B.map (algebraMap F R)).mulVec x) i := by
  simp [mvPolynomialInProof_60, Matrix.mulVec, dotProduct, Matrix.map_apply]

def mvPolynomialInProof_689 (A B : Matrix (Fin 2) (Fin 2) F) (p : Fin 2 → MvPolynomial (Fin 2) F) (e : Fin 2) :
    MvPolynomial (Fin 2) F :=
  ∑ j, C (A e j) * bind₁ (mvPolynomialInProof_60 B) (p j)

theorem mvPolynomialIsHomogeneous_85 {δ : ℕ} (A B : Matrix (Fin 2) (Fin 2) F)
    {p : Fin 2 → MvPolynomial (Fin 2) F} (hp : ∀ j, (p j).IsHomogeneous δ) (e : Fin 2) :
    (mvPolynomialInProof_689 A B p e).IsHomogeneous δ := by
  refine IsHomogeneous.sum _ _ _ fun j _ => ?_
  have h : (bind₁ (mvPolynomialInProof_60 B) (p j)).IsHomogeneous (1 * δ) :=
    (hp j).aeval _ (mvPolynomialIsHomogeneous_36 B)
  simpa using (isHomogeneous_C (Fin 2) (A e j)).mul h

theorem aevalEqAlgebraMap_34 {R : Type} [CommRing R] [Algebra F R] (A B : Matrix (Fin 2) (Fin 2) F)
    (p : Fin 2 → MvPolynomial (Fin 2) F) (y : Fin 2 → R) :
    (fun e => aeval y (mvPolynomialInProof_689 A B p e)) =
      (A.map (algebraMap F R)).mulVec (fun j => aeval ((B.map (algebraMap F R)).mulVec y) (p j)) := by
  funext e
  simp only [mvPolynomialInProof_689, map_sum, map_mul, aeval_C, aeval_bind₁, mvPolynomialEqAeval_10, Matrix.mulVec,
    dotProduct, Matrix.map_apply]
  rfl

end ArithmeticCondition_242

open ArithmeticCondition_242 in
theorem matrixGeneralLinearGroup_5 : ArithmeticCondition_242 := by
  intro F _ δ f M
  set A : Matrix (Fin 2) (Fin 2) F := (M : Matrix (Fin 2) (Fin 2) F) with hA
  set B : Matrix (Fin 2) (Fin 2) F := ((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) with hB
  have hBA : B * A = 1 := by
    rw [hA, hB, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
  have hAB : A * B = 1 := by
    rw [hA, hB, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
  refine ⟨⟨mvPolynomialInProof_689 A B f.form, mvPolynomialIsHomogeneous_85 A B f.homogeneous, fun y hy => ?_⟩, fun x => ?_⟩
  · set φ := algebraMap F (AlgebraicClosure F)
    have hvImpl : (A.map φ).mulVec (fun j => aeval ((B.map φ).mulVec y) (f.form j)) = 0 := by
      rw [← aevalEqAlgebraMap_34]
      exact funext hy
    have hz : (fun j => aeval ((B.map φ).mulVec y) (f.form j)) = 0 := by
      have := congrArg (B.map φ).mulVec hvImpl
      rwa [Matrix.mulVec_mulVec, ← Matrix.map_mul, hBA, Matrix.map_one _ φ.map_zero φ.map_one,
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
    have hBy := f.coprime _ (fun j => congrFun hz j)
    have := congrArg (A.map φ).mulVec hBy
    rwa [Matrix.mulVec_mulVec, ← Matrix.map_mul, hAB, Matrix.map_one _ φ.map_zero φ.map_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at this
  · have h := aevalEqAlgebraMap_34 (R := F) A B f.form (A.mulVec x)
    simp only [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id] at h
    rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] at h
    rw [← hA]
    show (fun e => eval (A.mulVec x) (mvPolynomialInProof_689 A B f.form e)) = A.mulVec (fun j => eval x (f.form j))
    exact h

end Arithmetic.PreperiodicPoints
