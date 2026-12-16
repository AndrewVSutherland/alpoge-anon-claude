module
public import P.EllipticGaloisImages.WeierstrassAffinePoints.Subgroup

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

open Classical in
theorem xRepIdentity_5 {K : Type} [Field K] (W : WeierstrassCurve K) {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hx : P.xRep 0 ≠ Q.xRep 0) :
    ((P + Q).xRep 0 + (P - Q).xRep 0) * (P.xRep 0 - Q.xRep 0) ^ 2 =
        corollariesInProof_42 W (P.xRep 0) (Q.xRep 0) ∧
      (P + Q).xRep 0 * (P - Q).xRep 0 * (P.xRep 0 - Q.xRep 0) ^ 2 =
        corollariesInProof_43 W (P.xRep 0) (Q.xRep 0) := by
  rcases P with _ | ⟨mvPolynomialGt_4, submoduleZMod_12, hP'⟩
  · exact (hP rfl).elim
  rcases Q with _ | ⟨xQ, yQ, hQ'⟩
  · exact (hQ rfl).elim
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx ⊢
  have h₁ : (Affine.Point.some mvPolynomialGt_4 submoduleZMod_12 hP' + .some xQ yQ hQ').xRep 1 = 1 := by
    rw [Affine.Point.xRep_add_of_X_ne hP' hQ' hx]; rfl
  have h₂ : (Affine.Point.some mvPolynomialGt_4 submoduleZMod_12 hP' - .some xQ yQ hQ').xRep 1 = 1 := by
    rw [Affine.Point.xRep_sub_of_X_ne hP' hQ' hx]; rfl
  obtain ⟨c, -, h⟩ :=
    Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x (.some mvPolynomialGt_4 submoduleZMod_12 hP') (.some xQ yQ hQ')
  rw [Affine.Point.addSubMap_sym2x_some_some, Affine.Point.sym2x_eq, h₁, h₂] at h
  have e₀ := congrFun h 0
  have e₁ := congrFun h 1
  have e₂ := congrFun h 2
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, mul_one, one_mul, Pi.smul_apply,
    Matrix.cons_val_zero, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val] at e₀ e₁ e₂
  subst e₂
  refine ⟨?_, ?_⟩
  · rw [corollariesInProof_42, ← e₁]
    ring
  · rw [corollariesInProof_43, ← e₀]
    ring

end Corollaries
