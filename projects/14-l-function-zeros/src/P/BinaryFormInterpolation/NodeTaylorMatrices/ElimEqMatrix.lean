module

public import P.BinaryFormInterpolation.NodeTaylorMatrices.InjectiveNode
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ComapSubmoduleIdentity
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelBound

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

namespace TaylorMatrix

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (node : Fin k → ℤ)

namespace IdealMvPolynomialBaseDenData

def elimEqMatrix (b : ℕ) (v : Fin k) : Matrix (Fin (2 * b)) (Fin (2 * b)) ℤ :=
  polyMulMatrix (Polynomial.taylor (node v) (univErase_2 node v ^ (2 * b))) (2 * b) (2 * b)

theorem matrixIdentity_739 (b : ℕ) : matrixInProof_55 node b * PbImpl node b = Matrix.blockDiagonal (elimEqMatrix node b) := by
  rw [matrixIdentity_768]
  ext ⟨m, v⟩ ⟨m', v'⟩
  simp [Matrix.blockDiagonal_apply, elimEqMatrix]

theorem nodeEqZero_4 (b : ℕ) (v : Fin k) (i j : Fin (2 * b)) (h : i < j) : elimEqMatrix node b v i j = 0 := by
  simp only [elimEqMatrix, polyMulMatrix]
  rw [Polynomial.coeff_mul_X_pow', if_neg (not_le.mpr (show (i : ℕ) < j from h))]

theorem nodeEqUnivErase (b : ℕ) (v : Fin k) (i : Fin (2 * b)) :
    elimEqMatrix node b v i i = (univErase_2 node v).eval (node v) ^ (2 * b) := by
  simp only [elimEqMatrix, polyMulMatrix]
  rw [Polynomial.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, Polynomial.taylor_coeff_zero,
    Polynomial.eval_pow]

theorem univEraseNeZero (hinj : Function.Injective node) (v : Fin k) : (univErase_2 node v).eval (node v) ≠ 0 := by
  simp only [univErase_2, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr fun h => ?_
  exact (Finset.mem_erase.mp hw).1 (hinj h).symm

theorem matrixNeZero_89 (hinj : Function.Injective node) (b : ℕ) (v : Fin k) (i : Fin (2 * b)) :
    intMatrixCast ℚ (elimEqMatrix node b v) i i ≠ 0 := by
  simp only [intMatrixCast, Matrix.map_apply, nodeEqUnivErase]
  exact_mod_cast pow_ne_zero _ (univEraseNeZero node hinj v)

theorem matrixEqZero_147 (b : ℕ) (v : Fin k) (i j : Fin (2 * b)) (h : i < j) :
    intMatrixCast ℚ (elimEqMatrix node b v) i j = 0 := by
  simp [intMatrixCast, Matrix.map_apply, nodeEqZero_4 node b v i j h]

theorem matrixIdentity_1132 (b : ℕ) :
    intMatrixCast ℚ (matrixInProof_55 node b) * intMatrixCast ℚ (PbImpl node b) = Matrix.blockDiagonal fun v => intMatrixCast ℚ (elimEqMatrix node b v) := by
  have h : intMatrixCast ℚ (matrixInProof_55 node b * PbImpl node b) = intMatrixCast ℚ (matrixInProof_55 node b) * intMatrixCast ℚ (PbImpl node b) :=
    Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [← h, matrixIdentity_739]
  exact Matrix.blockDiagonal_map _ _ Int.cast_zero

theorem isUnitMatrix_2 (hinj : Function.Injective node) (b : ℕ) :
    IsUnit (intMatrixCast ℚ (matrixInProof_55 node b) * intMatrixCast ℚ (PbImpl node b)).det := by
  rw [matrixIdentity_1132, Matrix.det_blockDiagonal, isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  rw [Matrix.det_of_isLowerTriangular _ fun i j h => matrixEqZero_147 node b v i j (OrderDual.toDual_lt_toDual.mp h)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => matrixNeZero_89 node hinj b v i

theorem comapSubmoduleIdentity_93 (hinj : Function.Injective node) (b : ℕ) {U : Fin k → Fin (2 * b) → A.M.Sub Unit}
    (hU : ∀ v, Monotone (U v)) :
    (subInProof_96 U).comap (intMatrixCast ℚ (matrixInProof_55 node b) * intMatrixCast ℚ (PbImpl node b)) = subInProof_96 U := by
  rw [matrixIdentity_1132]
  unfold subInProof_96
  rw [SubmoduleSystem.Sub.productSubmodulesIdentity_2]
  congr 1
  funext v
  exact comapSubmoduleIdentity_27 (hU v) (matrixEqZero_147 node b v) (matrixNeZero_89 node hinj b v)

end IdealMvPolynomialBaseDenData

theorem matrixEqPull (hinj : Function.Injective node) (b : ℕ) {U : Fin k → Fin (2 * b) → A.M.Sub Unit}
    (hU : ∀ v, Monotone (U v)) :
    ((subInProof_96 U).map (intMatrixCast ℚ (PbImpl node b)) : A.M.Sub (Fin (2 * b) × Fin k)) = pull node b (subInProof_96 U) ∧
      ((pull node b (subInProof_96 U)).map (intMatrixCast ℚ (matrixInProof_55 node b)) : A.M.Sub (Fin (2 * b) × Fin k)) = subInProof_96 U := by
  have hD := IdealMvPolynomialBaseDenData.isUnitMatrix_2 node hinj b
  rw [Matrix.det_mul] at hD
  have hT : IsUnit (intMatrixCast ℚ (matrixInProof_55 node b)).det := isUnit_of_mul_isUnit_left hD
  have hP : IsUnit (intMatrixCast ℚ (PbImpl node b)).det := isUnit_of_mul_isUnit_right hD
  have hV := IdealMvPolynomialBaseDenData.comapSubmoduleIdentity_93 (A := A) node hinj b hU
  unfold pull
  constructor
  · rw [SubmoduleSystem.Sub.comapSubmoduleIdentity (Matrix.mul_nonsing_inv _ hP) (Matrix.nonsing_inv_mul _ hP)]
    have hTe : intMatrixCast ℚ (matrixInProof_55 node b) =
        (intMatrixCast ℚ (matrixInProof_55 node b) * intMatrixCast ℚ (PbImpl node b)) * (intMatrixCast ℚ (PbImpl node b))⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.mul_one]
    rw [hTe, ← SubmoduleSystem.Sub.comapEqV, hV]
  · rw [SubmoduleSystem.Sub.comapSubmoduleEqSub, SubmoduleSystem.Sub.comapSubmoduleIdentity (Matrix.mul_nonsing_inv _ hT) (Matrix.nonsing_inv_mul _ hT),
      SubmoduleSystem.Sub.subEqTop_2, top_inf_eq]

end TaylorMatrix

end ArtinLSeries.NodeInterpolation
