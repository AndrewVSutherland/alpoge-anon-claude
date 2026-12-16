import Mathlib
import P.SiegelModularVarieties.SiegelSpaceAction.SymFromRows
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelModularVarieties.SequenceOfBlowupsCondition

open scoped Kronecker

variable {g : ℕ}

private def matrixInProof_27 (T : matrixSymplecticGroup g ℝ) : matrixSymplecticGroup g ℝ := -(Matrix.J (Fin g) ℝ * T)

private def matrixInProof_717 (T : matrixSymplecticGroup g ℝ) : matrixSymplecticGroup g ℝ := -(T * Matrix.J (Fin g) ℝ)

private def mvPolynomialInProof_55 (i k : nonUnitalSubalgebra g) : MvPolynomial (nonUnitalSubalgebra g × nonUnitalSubalgebra g) ℝ :=
  -∑ m, MvPolynomial.C (Matrix.J (Fin g) ℝ i m) * MvPolynomial.X (m, k)

private def mvPolynomialInProof_942 (l j : nonUnitalSubalgebra g) : MvPolynomial (nonUnitalSubalgebra g × nonUnitalSubalgebra g) ℝ :=
  -∑ m, MvPolynomial.X (l, m) * MvPolynomial.C (Matrix.J (Fin g) ℝ m j)

private def mvPolynomialInProof_856 (a b : nonUnitalSubalgebra g × nonUnitalSubalgebra g) : MvPolynomial (nonUnitalSubalgebra g × nonUnitalSubalgebra g) ℝ :=
  mvPolynomialInProof_55 a.1 b.1 * mvPolynomialInProof_942 b.2 a.2

private theorem mvPolynomialEqMatrix_14 (T : matrixSymplecticGroup g ℝ) :
    matrixMvPolynomial_6 mvPolynomialInProof_856 T = matrixInProof_27 T ⊗ₖ (matrixInProof_717 T)ᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [matrixMvPolynomial_6, mvPolynomialInProof_856, mvPolynomialInProof_55, mvPolynomialInProof_942, of_apply, map_mul, map_neg, map_sum,
    MvPolynomial.eval_C, MvPolynomial.eval_X, kroneckerMap_apply, transpose_apply, matrixInProof_27,
    matrixInProof_717, Matrix.neg_apply, Matrix.mul_apply]

private def matrixInProof_656 (g : ℕ) : submoduleAddSubmonoid g →* Matrix (nonUnitalSubalgebra g × nonUnitalSubalgebra g) (nonUnitalSubalgebra g × nonUnitalSubalgebra g) ℤ where
  toFun γ := γ.1 ⊗ₖ (γ⁻¹).1ᵀ
  map_one' := by simp
  map_mul' γ δ := by
    rw [_root_.mul_inv_rev, Submonoid.coe_mul, Submonoid.coe_mul, transpose_mul, mul_kronecker_mul]

private def matrixInProof_879 (g : ℕ) : matrixSymplecticGroup g ℝ →ₗ[ℝ] Matrix (nonUnitalSubalgebra g × nonUnitalSubalgebra g) (nonUnitalSubalgebra g × nonUnitalSubalgebra g) ℝ where
  toFun a := a ⊗ₖ 1 - 1 ⊗ₖ aᵀ
  map_add' a b := by
    simp only [add_kronecker, transpose_add, kronecker_add]
    abel
  map_smul' r a := by
    simp only [smul_kronecker, transpose_smul, kronecker_smul, RingHom.id_apply, smul_sub]

private theorem matrixEqMul_90 (γ : submoduleAddSubmonoid g) (b : matrixSymplecticGroup g ℤ) :
    matrixInProof_656 g γ *ᵥ (fun e => b e.1 e.2) = fun e => (γ.1 * b * (γ⁻¹).1) e.1 e.2 := by
  funext e
  simp only [matrixInProof_656, MonoidHom.coe_mk, OneHom.coe_mk, mulVec, dotProduct, kroneckerMap_apply,
    transpose_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem matrixEqMul_76 (a b : matrixSymplecticGroup g ℝ) :
    matrixInProof_879 g a *ᵥ (fun e => b e.1 e.2) = fun e => (a * b - b * a) e.1 e.2 := by
  funext e
  simp only [matrixInProof_879, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct, Matrix.sub_apply,
    kroneckerMap_apply, transpose_apply, one_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, mul_ite, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.mem_univ, ite_true, Finset.sum_const_zero]
  simp only [mul_comm]

private theorem matrixPosDef_14 (T : matrixSymplecticGroup g ℝ) (hT : MatrixPosDefCondition_9 T) :
    (matrixInProof_27 T ⊗ₖ (matrixInProof_717 T)ᵀ).PosDef := by
  obtain ⟨hsq, -, hpos⟩ := hT
  have injectivePos_2 : (matrixInProof_27 T).PosDef := hpos
  have hmul : matrixInProof_27 T * matrixInProof_717 T = 1 := by
    simp only [matrixInProof_27, matrixInProof_717, neg_mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T T, hsq, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, J_squared, neg_neg]
  rw [← Matrix.inv_eq_right_inv hmul]
  exact injectivePos_2.kronecker injectivePos_2.inv.transpose

private theorem castMatrixIdentity_10 (γ : submoduleAddSubmonoid g) :
    (matrixInProof_656 g γ).map (Int.cast : ℤ → ℝ) = castMatrix ℝ γ ⊗ₖ (castMatrix ℝ γ⁻¹)ᵀ := by
  ext a b
  simp [matrixInProof_656, castMatrix]

private theorem castMatrixMemSymplecticGroup (γ : submoduleAddSubmonoid g) : castMatrix ℝ γ ∈ symplecticGroup (Fin g) ℝ := by
  have hJImpl : (Matrix.J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = Matrix.J (Fin g) ℝ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, one_apply]
  rw [SymplecticGroup.mem_iff]
  have h := congrArg (fun M => M.map (Int.cast : ℤ → ℝ)) (SymplecticGroup.mem_iff.mp γ.2)
  simpa [castMatrix, Matrix.map_mul_intCast, transpose_map, hJImpl] using h

private theorem mulEqOne_54 (γ : submoduleAddSubmonoid g) : castMatrix ℝ γ⁻¹ * castMatrix ℝ γ = 1 := by
  simp only [castMatrix]
  rw [← Matrix.map_mul_intCast, ← Submonoid.coe_mul, inv_mul_cancel]
  simp

private theorem matrixIdentity_1277 (A C T : matrixSymplecticGroup g ℝ) (hCA : C * A = 1)
    (hA : Aᵀ * Matrix.J (Fin g) ℝ * A = Matrix.J (Fin g) ℝ)
    (hC : C * Matrix.J (Fin g) ℝ * Cᵀ = Matrix.J (Fin g) ℝ) :
    (A ⊗ₖ Cᵀ)ᵀ * (matrixInProof_27 (A * T * C) ⊗ₖ (matrixInProof_717 (A * T * C))ᵀ) * (A ⊗ₖ Cᵀ) =
      matrixInProof_27 T ⊗ₖ (matrixInProof_717 T)ᵀ := by
  rw [← kroneckerMap_transpose, transpose_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul]
  congr 1
  · simp only [matrixInProof_27, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
    rw [show Aᵀ * (Matrix.J (Fin g) ℝ * (A * T * C)) * A =
        Aᵀ * Matrix.J (Fin g) ℝ * A * T * (C * A) by simp only [Matrix.mul_assoc], hA, hCA,
      Matrix.mul_one]
  · rw [show C * (matrixInProof_717 (A * T * C))ᵀ * Cᵀ = (C * matrixInProof_717 (A * T * C) * Cᵀ)ᵀ by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]]
    congr 1
    simp only [matrixInProof_717, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
    rw [show C * (A * T * C * Matrix.J (Fin g) ℝ) * Cᵀ =
        C * A * T * (C * Matrix.J (Fin g) ℝ * Cᵀ) by simp only [Matrix.mul_assoc], hCA, hC,
      Matrix.one_mul]

private theorem mvPolynomialIdentity_594 (γ : submoduleAddSubmonoid g) (T : matrixSymplecticGroup g ℝ) :
    ((matrixInProof_656 g γ).map (Int.cast : ℤ → ℝ))ᵀ * matrixMvPolynomial_6 mvPolynomialInProof_856 (castMatrixMatrix ℝ γ T) *
      (matrixInProof_656 g γ).map (Int.cast : ℤ → ℝ) = matrixMvPolynomial_6 mvPolynomialInProof_856 T := by
  rw [castMatrixIdentity_10, mvPolynomialEqMatrix_14, mvPolynomialEqMatrix_14]
  exact matrixIdentity_1277 _ _ T (mulEqOne_54 γ) (SymplecticGroup.mem_iff'.mp (castMatrixMemSymplecticGroup γ))
    (SymplecticGroup.mem_iff.mp (castMatrixMemSymplecticGroup γ⁻¹))

private theorem matrixIdentity_1350 (F : submoduleInProof_9 g → matrixSymplecticGroup g ℝ) (v w : submoduleInProof_9 g)
    (hF : ∀ a b, DifferentiableAt ℝ (fun y => F y a b) v) :
    matrixInProof_35 ℝ (fun y => matrixInProof_27 (F y) ⊗ₖ (matrixInProof_717 (F y))ᵀ) v w =
      matrixInProof_27 (matrixInProof_35 ℝ F v w) ⊗ₖ (matrixInProof_717 (F v))ᵀ + matrixInProof_27 (F v) ⊗ₖ (matrixInProof_717 (matrixInProof_35 ℝ F v w))ᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [matrixInProof_35, of_apply, kroneckerMap_apply, transpose_apply, matrixInProof_27, matrixInProof_717,
    Matrix.neg_apply, Matrix.mul_apply, Matrix.add_apply]
  have h1 : HasFDerivAt (fun y => -∑ m, Matrix.J (Fin g) ℝ i m * F y m k)
      (-∑ m, Matrix.J (Fin g) ℝ i m • fderiv ℝ (fun y => F y m k) v) v :=
    (HasFDerivAt.fun_sum fun m _ => (hF m k).hasFDerivAt.const_mul (Matrix.J (Fin g) ℝ i m)).neg
  have h2 : HasFDerivAt (fun y => -∑ m, F y l m * Matrix.J (Fin g) ℝ m j)
      (-∑ m, Matrix.J (Fin g) ℝ m j • fderiv ℝ (fun y => F y l m) v) v :=
    (HasFDerivAt.fun_sum fun m _ => (hF l m).hasFDerivAt.mul_const (Matrix.J (Fin g) ℝ m j)).neg
  rw [HasFDerivAt.fderiv (f := fun y => (-∑ m, Matrix.J (Fin g) ℝ i m * F y m k) *
    -∑ m, F y l m * Matrix.J (Fin g) ℝ m j) (h1.mul h2)]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_eq_mul]
  simp only [mul_comm]
  ring

private theorem matrixIdentity_981 (T D : matrixSymplecticGroup g ℝ) (hsq : T * T = -1) (hD : D * T + T * D = 0) :
    matrixInProof_27 D ⊗ₖ (matrixInProof_717 T)ᵀ + matrixInProof_27 T ⊗ₖ (matrixInProof_717 D)ᵀ =
      matrixInProof_27 T ⊗ₖ (matrixInProof_717 T)ᵀ * matrixInProof_879 g (-(T * D)) := by
  have hTotalDegreeEqBy : matrixInProof_27 T * -(T * D) = matrixInProof_27 D := by
    simp only [matrixInProof_27, neg_mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T T D, hsq, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg]
  have algebraMapInProof_152 : -(T * D) * matrixInProof_717 T = -matrixInProof_717 D := by
    have hbalanced : D * T = -(T * D) := eq_neg_of_add_eq_zero_left hD
    simp only [matrixInProof_717, neg_mul_neg, neg_neg]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc D T, hbalanced, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc T (T * D), ← Matrix.mul_assoc T T D, hsq, Matrix.neg_mul, Matrix.one_mul,
      Matrix.neg_mul, neg_neg]
  simp only [matrixInProof_879, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sub, ← mul_kronecker_mul,
    Matrix.mul_one]
  rw [hTotalDegreeEqBy, ← transpose_mul, algebraMapInProof_152]
  ext a b
  simp [kroneckerMap_apply]

theorem idealConditionMatrix : IdealConditionBlockDiagonalCondition := by
  intro _ hJ1 _ idealCondition extInProof_18 g
  refine ⟨{ ρ := matrixInProof_656 g, matrixInProof_114 := matrixInProof_879 g, Hp := mvPolynomialInProof_856, pos := ?_, inv := ?_, aevalEqPolynomial := ?_ },
    matrixEqMul_90, matrixEqMul_76⟩
  · intro v hvImpl
    rw [mvPolynomialEqMatrix_14]
    exact matrixPosDef_14 _ (hJ1 g (sym v) hvImpl).2.1
  · intro γ v hvImpl
    rw [((idealCondition g).2.2 γ).2 v hvImpl]
    exact mvPolynomialIdentity_594 γ (castAddNatAdd v)
  · intro v hvImpl w
    obtain ⟨hI, hpp⟩ := extInProof_18 g v hvImpl w
    have hsq : castAddNatAdd v * castAddNatAdd v = -1 := (hJ1 g (sym v) hvImpl).2.1.1
    have hD : matrixInProof_35 ℝ castAddNatAdd v w * castAddNatAdd v + castAddNatAdd v * matrixInProof_35 ℝ castAddNatAdd v w = 0 := by
      simpa [pp, LinearMap.mem_ker] using hpp
    have hdiff : ∀ a b, DifferentiableAt ℝ (fun y => castAddNatAdd y a b) v := fun a b =>
      ((idealCondition g).2.1 a b v hvImpl).differentiableAt
    simp_rw [mvPolynomialEqMatrix_14]
    rw [matrixIdentity_1350 castAddNatAdd v w hdiff, hI]
    exact matrixIdentity_981 _ _ hsq hD

end SiegelModularVarieties.SequenceOfBlowupsCondition
