module

public import P.BinaryFormInterpolation.RationalMapPullbacks.PrimeNeZeroCondition
public import P.BinaryFormInterpolation.RationalMapPullbacks.ValMkTransport

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ResidueGeometry

theorem submoduleSystemIdentity_11 {A : ArithmeticGaussianGeometry} {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (v : Fin k) (a : ℤ) (e : ℕ) :
    SubmoduleSystem.Sub.comap (BinaryForms.linearMulMatrix (E.g v 0 0) (E.g v 0 1) e) (subInProof_26 E v (a + 1) (e + 1)) = subInProof_26 E v a e := by
  have hg := E.det v
  have hu : E.g v * (E.g v)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg)
  have h00Impl : E.g v 0 0 * (E.g v)⁻¹ 0 0 + E.g v 0 1 * (E.g v)⁻¹ 1 0 = 1 := by
    have := congrFun (congrFun hu 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01Impl : E.g v 0 0 * (E.g v)⁻¹ 0 1 + E.g v 0 1 * (E.g v)⁻¹ 1 1 = 0 := by
    have := congrFun (congrFun hu 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  show SubmoduleSystem.Sub.comap _ (SubmoduleSystem.Sub.map (BinaryForms.symPowMatrix (E.g v) (e + 1)) (subInProof_97 (E.z v) (a + 1) (e + 1))) =
    SubmoduleSystem.Sub.map (BinaryForms.symPowMatrix (E.g v) e) (subInProof_97 (E.z v) a e)
  rw [submoduleSystemIdentity_14 hg, h00Impl, h01Impl, submoduleSystemIdentity_16]

theorem submoduleSystemIdentity_38 {A : ArithmeticGaussianGeometry} {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (v : Fin k) (a : ℤ) (e : ℕ) {α β : ℚ}
    (h : α * E.g v 0 1 ≠ β * E.g v 0 0) :
    SubmoduleSystem.Sub.comap (BinaryForms.linearMulMatrix α β e) (subInProof_26 E v a (e + 1)) = subInProof_26 E v a e := by
  have hg := E.det v
  have hb : α * (E.g v)⁻¹ 0 1 + β * (E.g v)⁻¹ 1 1 ≠ 0 := by
    have e1 : (E.g v)⁻¹ 0 1 = (E.g v).det⁻¹ * -E.g v 0 1 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    have e2 : (E.g v)⁻¹ 1 1 = (E.g v).det⁻¹ * E.g v 0 0 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    rw [e1, e2]
    have e3Impl : α * ((E.g v).det⁻¹ * -E.g v 0 1) + β * ((E.g v).det⁻¹ * E.g v 0 0) =
        (E.g v).det⁻¹ * (β * E.g v 0 0 - α * E.g v 0 1) := by ring
    rw [e3Impl]
    exact mul_ne_zero (inv_ne_zero hg) (sub_ne_zero.mpr (Ne.symm h))
  show SubmoduleSystem.Sub.comap _ (SubmoduleSystem.Sub.map (BinaryForms.symPowMatrix (E.g v) (e + 1)) (subInProof_97 (E.z v) a (e + 1))) =
    SubmoduleSystem.Sub.map (BinaryForms.symPowMatrix (E.g v) e) (subInProof_97 (E.z v) a e)
  rw [submoduleSystemIdentity_14 hg, submoduleSystemIdentity_23 _ _ _ _ hb]

theorem submoduleSystemLeAdd {A : ArithmeticGaussianGeometry} {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (v : Fin k) (a : ℤ) (e : ℕ) (α β : ℚ) :
    SubmoduleSystem.Sub.map (BinaryForms.linearMulMatrix α β e) (subInProof_26 E v a e) ≤ subInProof_26 E v a (e + 1) := by
  have hg := E.det v
  rw [SubmoduleSystem.Sub.comapSubmoduleIff]
  show SubmoduleSystem.Sub.map (BinaryForms.symPowMatrix (E.g v) e) (subInProof_97 (E.z v) a e) ≤
    SubmoduleSystem.Sub.comap _ (SubmoduleSystem.Sub.map (BinaryForms.symPowMatrix (E.g v) (e + 1)) (subInProof_97 (E.z v) a (e + 1)))
  rw [submoduleSystemIdentity_14 hg]
  exact SubmoduleSystem.Sub.monoIdentity _ (submoduleSystemBound_3 _ _ _ _ _)

end ZeroFreeHalfPlane
