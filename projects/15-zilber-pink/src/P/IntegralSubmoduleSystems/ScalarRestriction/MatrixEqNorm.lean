module
public import P.GaloisGaussianGeometry.BaseGeometryExistence.Pair

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.ExistsPrimeAddOrderOfDvdCardAbsTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem matrixEqNorm_4 (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) :
    (idealMemAdjoin ω (a • (1 : Matrix κ κ O))).det = Algebra.norm ℤ a ^ Fintype.card κ := by
  have h : idealMemAdjoin ω (a • (1 : Matrix κ κ O)) =
      Matrix.kroneckerMap (· * ·) (1 : Matrix κ κ ℤ) (Algebra.leftMulMatrix ω a) := by
    ext ⟨k, d⟩ ⟨i, c⟩
    rw [Matrix.kroneckerMap_apply, Algebra.leftMulMatrix_eq_repr_mul]
    by_cases hki : k = i
    · subst hki
      simp [idealMemAdjoin]
    · simp [idealMemAdjoin, hki]
  rw [h, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul, Algebra.norm_eq_matrix_det ω]

end ZeroFreeHalfPlane.Field.ExistsPrimeAddOrderOfDvdCardAbsTheory
