module
public import P.ThetaNullHeights.SymmetricForms.MatrixMvPolynomialCondition
public import P.ThetaNullHeights.SymmetricForms.WNeRange

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftPositivityCondition

open MvPolynomial Matrix

theorem matrixIdentity_969 {g : ℕ} {ε : Type} (h : ε → Fin g → ℂ) (Λ : Matrix (Fin g) (Fin g) ℂ)
    (E : Fin g → ε) (hΛ : IsUnit Λ.det) (j : Fin g) :
    ∑ j', C (h (E j') j) * (((Matrix.of fun i => h (E i) ᵥ* Λ).map C).updateRow j' X).det =
      C (Matrix.of fun i => h (E i) ᵥ* Λ).det * ∑ l, C (Λ⁻¹ l j) * (X l : MvPolynomial (Fin g) ℂ) := by
  set A : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i => h (E i) ᵥ* Λ with hAEqAdd
  set castInProof_2 : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := A.map C with hasCompactSupportInProof_5
  set hPowIdentity_105 : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := Λ.map C with hCardLePow_2
  set matrixMvPolynomial_43 : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := Λ⁻¹.map C with matrixMvPolynomial_42
  set Hc : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := Matrix.of fun i l => C (h (E i) l) with hHc
  have hA : castInProof_2 = Hc * hPowIdentity_105 := by
    ext a l
    simp [hasCompactSupportInProof_5, hAEqAdd, hHc, hCardLePow_2, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  set cof : Fin g → MvPolynomial (Fin g) ℂ := fun j' => (castInProof_2.updateRow j' X).det with hValuedStrictBound
  have hcrImpl : cramer castInProof_2ᵀ X = cof := by
    funext j'
    rw [cramer_apply, updateCol_transpose, det_transpose]
  have key := mulVec_cramer castInProof_2ᵀ X
  rw [hcrImpl, det_transpose] at key
  have hinv : matrixMvPolynomial_43ᵀ * hPowIdentity_105ᵀ = 1 := by
    rw [← transpose_mul, matrixMvPolynomial_42, hCardLePow_2, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hΛ,
      Matrix.map_one _ (map_zero C) (map_one C), transpose_one]
  have h1 : Hcᵀ *ᵥ cof = castInProof_2.det • (matrixMvPolynomial_43ᵀ *ᵥ X) := by
    have h2 := congrArg (fun v => matrixMvPolynomial_43ᵀ *ᵥ v) key
    simp only [hA, transpose_mul, mulVec_mulVec, ← Matrix.mul_assoc, hinv, Matrix.one_mul, mulVec_smul] at h2
    rw [hA]
    exact h2
  have h3 := congrFun h1 j
  simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul, hHc, matrixMvPolynomial_42, Matrix.of_apply,
    Matrix.map_apply] at h3
  rw [RingHom.map_det]
  exact h3

theorem algHomCompApply : MatrixMvPolynomialCondition_16 := by
  intro g s D ε _ _ h Λ E Ψ hΛ hΨ
  rw [← AlgHom.comp_apply, comp_aeval]
  have hvar : ∀ q : Fin s × Fin g, aeval (fun p : Fin s × ε => ∑ j, if E j = p.2 then
      rename (fun l => (p.1, l)) (((Matrix.of fun i => h (E i) ᵥ* Λ).map C).updateRow j X).det else 0)
        (∑ e, C (h e q.2) * X (q.1, e)) =
      C (Matrix.of fun i => h (E i) ᵥ* Λ).det * ∑ l, C (Λ⁻¹ l q.2) * X (q.1, l) := by
    intro q
    simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h1 := congrArg (rename fun l => (q.1, l)) (matrixIdentity_969 h Λ E hΛ q.2)
    simp only [map_sum, map_mul, rename_C, rename_X, Finset.mul_sum] at h1
    exact h1
  simp_rw [hvar]
  rw [Arithmetic.MatrixConditionSubmonoidSingleData.aevalIdentity_79 hΨ, ← map_pow]

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftPositivityCondition
