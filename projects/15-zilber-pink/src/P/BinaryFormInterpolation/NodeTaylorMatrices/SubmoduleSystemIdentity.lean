module

public import P.BinaryFormInterpolation.RationalMapPullbacks.SubErase
public import P.BinaryFormInterpolation.RationalMapPullbacks.SubLeSubmoduleSystem

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ResidueGeometry NatDegreeMulLeReflectMulTheory

theorem injectiveEqSum_2 {A : ArithmeticGaussianGeometry} {k : ℕ} (hk : 1 ≤ k) (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (h₀ : E.subalgebraMvPolynomial (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : PrimeNeZeroCondition_2 E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    ∃ subalgebraInProof_8 : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) ℤ, Function.Injective subalgebraInProof_8.mulVec ∧
      StepLogCondition_2 (intMatrixCast ℚ subalgebraInProof_8) ((2 * E.H) ^ (e + ∑ v, s v - 1)) ∧
      ArithmeticGaussianGeometry.rationalImage subalgebraInProof_8 (ArithmeticGaussianGeometry.directSumSubspace (subInProof_20 E s n e)
        (BinaryForms.piSubspace fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) =
        subInProof_20 E s (n + 1) (e + ∑ v, s v) := by
  exact ⟨matrixInProof_142 E s e, injectiveMatrix_21 E h₀ he, matrixInProof_536 E hk he, submoduleSystemEqSum_2 E h₀ hW n he⟩

theorem submoduleSystemIdentity_10 {A : ArithmeticGaussianGeometry} {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (h₀ : E.subalgebraMvPolynomial (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : PrimeNeZeroCondition_2 E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    SubmoduleSystem.Sub.map (BinaryForms.monomialRow ((0 : ℚ), (1 : ℚ)) (e + ∑ v, s v)) (subInProof_20 E s (n + 1) (e + ∑ v, s v)) =
      SubmoduleSystem.Sub.map (BinaryForms.monomialRow ((0 : ℚ), (1 : ℚ)) e) (subInProof_20 E s n e) := by
  have he0 : 0 < e := by omega
  have inlInr : 0 < e + ∑ v, s v := by omega
  have hc := coeffNeZero_5 E h₀ (s := s)
  apply le_antisymm
  · rw [← submoduleSystemEqSum_2 E h₀ hW n he, ArithmeticGaussianGeometry.rationalImage, SubmoduleSystem.Sub.hIdentity, SubmoduleSystem.Sub.comapSubmoduleIff, SubmoduleSystem.Sub.iffIffConst]
    intro z hz
    rw [SubmoduleSystem.Sub.directSumSubmodulesIffInl] at hz
    rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, arithmeticActionIdentity, arithmeticActionIdentity_29, map_add, map_sum]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p _ => ?_)
    · rw [arithmeticActionIdentity_42 inlInr, arithmeticActionEqCoeff _ he0 inlInr]
      refine SubmoduleSystem.Sub.specIffTop.2 ⟨(subInProof_47 E s).coeff 0 • (fun j => z (Sum.inl j)),
        Submodule.smul_mem _ _ hz.1, ?_⟩
      rw [map_smul, arithmeticActionIdentity_42 he0]
      funext u
      simp
    · have hy := subMembership_9 E hW n p ((BinaryForms.iffEquivIdentity _ _).1 hz.2 p)
      have hm := Submodule.smul_mem _ ((supportCoeff_4 s e (reflectMul E) p).coeff 0) (SubmoduleSystem.Sub.iffIffConst.1 (subLeSubmoduleSystem E h₀ hW n he) hy)
      rw [arithmeticActionIdentity_42 inlInr]
      convert hm using 1
      funext u
      simp [coeffInProof]
  · rw [SubmoduleSystem.Sub.comapSubmoduleIff, SubmoduleSystem.Sub.iffIffConst]
    intro x hx
    rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction]
    have h1 := hx
    rw [← submoduleSystemIdentity_6 E s n e] at h1
    refine SubmoduleSystem.Sub.specIffTop.2 ⟨((subInProof_47 E s).coeff 0)⁻¹ • arithmeticAction A.M.W (BinaryForms.polyMulMatrix (subInProof_47 E s) e (e + ∑ v, s v)) x,
      Submodule.smul_mem _ _ (SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.1 h1), ?_⟩
    rw [map_smul, arithmeticActionIdentity_42 inlInr, arithmeticActionIdentity_42 he0, arithmeticActionEqCoeff _ he0 inlInr]
    funext u
    simp [smul_smul, inv_mul_cancel₀ hc]

end ZeroFreeHalfPlane
