module
public import P.WittLinearExtension.WittFrames.SubmoduleZModCondition
public import P.WittLinearExtension.WittFrames.WittVectorTeichmuller
public import P.GaussianGeometryEstimates.Ultralimits.ZeroSmulLast
public import P.Framework.SubmoduleSystems.CAT0Geometry.PowEqMatrix
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel
public import P.Framework.GaussianModelRealization.PartitionPaths.ResidueGaussianGeometry
public import P.WittLinearExtension.WittFrames.DepthClip
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArtinLSeries.WittLinearExtension
namespace SubmoduleZModCondition_5
variable {p : ℕ} [Fact p.Prime]

theorem isUnitWittVector {ρ : Type} [Fintype ρ] [DecidableEq ρ] {M : Matrix ρ ρ (WittVectorSubfieldCarrier p)}
    (hM : IsUnit M.det) : OrthonormalCondition M := by
  have hdetImpl : IsUnit ((WittVector.constantCoeff : WittVectorSubfieldCarrier p →+* ResidueGeometry.PrimeFieldClosure p).mapMatrix M).det := by
    rw [← RingHom.map_det]; exact hM.map _
  have key := Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hdetImpl)
  unfold OrthonormalCondition
  convert key using 1
  funext α l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem matrixDiagonal {ρ : Type} [Fintype ρ] [DecidableEq ρ] {d : ρ → WittVectorSubfieldCarrier p} (hd : ∀ r, IsUnit (d r)) :
    OrthonormalCondition (Matrix.diagonal d) :=
  isUnitWittVector (by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.mpr hd)

theorem isUnitInProof_21 {v : WittVectorSubfieldCarrier p} (hvImpl : (p : WittVectorSubfieldCarrier p) ∣ v - 1) : IsUnit v := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  obtain ⟨y, hy⟩ := hvImpl
  have h0 : WittVector.constantCoeff (v - 1) = 0 := by
    rw [hy, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  rw [map_sub, map_one, sub_eq_zero, WittVector.constantCoeff_apply] at h0
  rw [h0]; exact one_ne_zero

theorem subMembershipBound_3 {n : ℕ} (f : Fin n → ℝ≥0) (m c : ℕ) : subMembership f (m + c) ≤ subMembership f m := by
  unfold subMembership
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : m + c ≤ (j : ℕ)
  · simp [h, show m ≤ (j : ℕ) by omega]
  · simp [h]

theorem matrixTransvection_2 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y) (s : WittVectorSubfieldCarrier p) :
    Matrix.transvection x y s =
      (1 : Matrix ρ ρ (WittVectorSubfieldCarrier p)).updateRow x (Pi.single x 1 + s • (Pi.single y 1 : ρ → WittVectorSubfieldCarrier p)) := by
  refine Matrix.ext fun r l => ?_
  by_cases hr : r = x
  · subst hr
    by_cases hl : l = r
    · subst hl; simp [Matrix.transvection, hxy.symm]
    · by_cases hLogBound_51 : l = y
      · subst hLogBound_51; simp [Matrix.transvection, hxy]
      · simp [Matrix.transvection, hl, hLogBound_51, Ne.symm hl, Ne.symm hLogBound_51]
  · simp [Matrix.transvection, hr, Ne.symm hr]

def transvectionInProof_2 {ρ : Type} [DecidableEq ρ] (x y : ρ) (v : (WittVectorSubfieldCarrier p)ˣ) : ρ → WittVectorSubfieldCarrier p :=
  fun r => if r = x then (v : WittVectorSubfieldCarrier p) else if r = y then ((v⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p) else 1

theorem matrixIdentity_395 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y) (v : (WittVectorSubfieldCarrier p)ˣ) :
    Matrix.diagonal (transvectionInProof_2 x y v) = Matrix.transvection x y (v : WittVectorSubfieldCarrier p) *
      (Matrix.transvection y x (-((v⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p)) * (Matrix.transvection x y (v : WittVectorSubfieldCarrier p) *
        (Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * Matrix.transvection x y (-1))))) := by
  rw [show Matrix.transvection x y (-1 : WittVectorSubfieldCarrier p) * (Matrix.transvection y x 1 * Matrix.transvection x y (-1)) =
      Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * (Matrix.transvection x y (-1) * 1)) by rw [mul_one]]
  have hvImpl : (v : WittVectorSubfieldCarrier p) * ((v⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p) = 1 := Units.mul_inv v
  refine Matrix.ext fun r l => ?_
  by_cases hrx : r = x
  · rw [hrx]
    simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
      Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, transvectionInProof_2, Matrix.diagonal_apply]
    by_cases hLogLeLx : l = x
    · rw [hLogLeLx]; simp [hxy.symm]
    · by_cases hLogBound_51 : l = y
      · rw [hLogBound_51]; simp [hxy, hvImpl]
      · simp [Ne.symm hLogLeLx, Ne.symm hLogBound_51]
  · by_cases hryImpl : r = y
    · rw [hryImpl]
      simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, transvectionInProof_2, Matrix.diagonal_apply]
      by_cases hLogLeLx : l = x
      · rw [hLogLeLx]; simp [hxy.symm]
      · by_cases hLogBound_51 : l = y
        · rw [hLogBound_51]; simp [hxy, hxy.symm]
        · simp [Ne.symm hLogLeLx, Ne.symm hLogBound_51]
    · simp only [Matrix.transvection_mul_apply_of_ne _ _ _ _ hrx, Matrix.transvection_mul_apply_of_ne _ _ _ _ hryImpl,
        transvectionInProof_2, Matrix.diagonal_apply, Matrix.one_apply, hrx, hryImpl, ite_false]

end SubmoduleZModCondition_5
end ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
