module
public import P.DiophantineApplications.AbcStatementSettings.Pair

@[expose] public section

noncomputable section
namespace Arithmetic.CharZeroIntermediateFieldCondition_4.TagMatrixIccData
open AbcStatement

def matrixInProof_224 (P : Pair) (v : Fin P.n → P.K) : Matrix (Fin P.n) (Fin P.n) P.K :=
  Matrix.of fun l j => P.aevalEqPolynomial j (v l) / v l

def derivationInProof_17 (P : Pair) (v : Fin P.n → P.K) (i : Fin P.n) : Derivation ℚ P.K P.K :=
  ∑ j, (matrixInProof_224 P v)⁻¹ j i • P.aevalEqPolynomial j

theorem derivationEqMatrix_2 (P : Pair) (v : Fin P.n → P.K) (i : Fin P.n) (w : P.K) :
    derivationInProof_17 P v i w = ∑ j, (matrixInProof_224 P v)⁻¹ j i * P.aevalEqPolynomial j w := by
  rw [derivationInProof_17, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp

theorem matrixIdentity_1290 (P : Pair) (v : Fin P.n → P.K) (w : Fin P.n → P.K) :
    (Matrix.of fun l i => derivationInProof_17 P v i (w l) / w l) = matrixInProof_224 P w * (matrixInProof_224 P v)⁻¹ := by
  ext l i
  simp only [Matrix.of_apply, Matrix.mul_apply, derivationEqMatrix_2, matrixInProof_224, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem matrixDetEqMatrix (P : Pair) (v : Fin P.n → P.K) (hvImpl : P.matrixDet v ≠ 0)
    (w : Fin P.n → P.K) :
    P.matrixDet w = (Matrix.of fun l i => derivationInProof_17 P v i (w l) / w l).det * P.matrixDet v := by
  have hu : IsUnit (matrixInProof_224 P v).det := isUnit_iff_ne_zero.2 hvImpl
  change (matrixInProof_224 P w).det = _ * (matrixInProof_224 P v).det
  rw [matrixIdentity_1290, ← Matrix.det_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu,
    Matrix.mul_one]

theorem matrixDetEqDerivation (P : Pair) (v : Fin P.n → P.K) (hvImpl : P.matrixDet v ≠ 0) (i : Fin P.n)
    (w : P.K) :
    P.matrixDet (Function.update v i w) = derivationInProof_17 P v i w / w * P.matrixDet v := by
  have hu : IsUnit (matrixInProof_224 P v).det := isUnit_iff_ne_zero.2 hvImpl
  set c : Fin P.n → P.K := fun l => derivationInProof_17 P v l w / w
  have hc : c = Matrix.vecMul (fun j => P.aevalEqPolynomial j w / w) (matrixInProof_224 P v)⁻¹ := by
    funext l
    simp only [c, Matrix.vecMul, dotProduct, derivationEqMatrix_2, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have mulLeAdd : (fun j => P.aevalEqPolynomial j w / w) = ∑ l, c l • matrixInProof_224 P v l := by
    have h : ∑ l, c l • matrixInProof_224 P v l = Matrix.vecMul c (matrixInProof_224 P v) := by
      funext j
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    rw [h, hc, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
  have hM : matrixInProof_224 P (Function.update v i w) =
      (matrixInProof_224 P v).updateRow i (∑ l, c l • matrixInProof_224 P v l) := by
    rw [← mulLeAdd]
    ext l j
    by_cases hl : l = i
    · subst hl
      simp [matrixInProof_224]
    · simp [matrixInProof_224, hl]
  change (matrixInProof_224 P (Function.update v i w)).det = _
  rw [hM, Matrix.det_updateRow_sum, smul_eq_mul]
  rfl

end Arithmetic.CharZeroIntermediateFieldCondition_4.TagMatrixIccData
