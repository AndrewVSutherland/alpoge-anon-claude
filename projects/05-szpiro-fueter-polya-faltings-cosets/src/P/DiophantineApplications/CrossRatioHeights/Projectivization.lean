module
public import P.DiophantineApplications.CrossRatioHeights.ArithmeticConditionCondition

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open Matrix

namespace ArithmeticConditionCondition_68

variable {F : Type} [Field F]

theorem zModNeZero_4 (M : GL (Fin 2) F) {v : Fin 2 → F} (hvImpl : v ≠ 0) :
    (M : Matrix (Fin 2) (Fin 2) F) *ᵥ v ≠ 0 := by
  intro h
  apply hvImpl
  have := congrArg (fun w => ((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ w) h
  rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this

def projectivizationInProof (M : GL (Fin 2) F) (P : Projectivization F (Fin 2 → F)) : Projectivization F (Fin 2 → F) :=
  Projectivization.mk F ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ P.rep) (zModNeZero_4 M P.rep_nonzero)

theorem projectivizationIdentity_2 (M : GL (Fin 2) F) (v : Fin 2 → F) (hvImpl : v ≠ 0) :
    projectivizationInProof M (Projectivization.mk F v hvImpl) =
      Projectivization.mk F ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ v) (zModNeZero_4 M hvImpl) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v hvImpl
  unfold projectivizationInProof
  rw [Projectivization.mk_eq_mk_iff]
  exact ⟨a, by rw [← ha, Units.smul_def, Units.smul_def, Matrix.mulVec_smul]⟩

theorem injectiveProjectivization (M : GL (Fin 2) F) : Function.Injective (projectivizationInProof M) := by
  intro P Q h
  unfold projectivizationInProof at h
  rw [Projectivization.mk_eq_mk_iff] at h
  obtain ⟨a, ha⟩ := h
  rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff]
  refine ⟨a, ?_⟩
  rw [Units.smul_def, ← Matrix.mulVec_smul] at ha
  have := congrArg (fun w => ((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ w) ha
  simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at this
  rwa [Units.smul_def]

theorem surjectiveProjectivization (M : GL (Fin 2) F) : Function.Surjective (projectivizationInProof M) := by
  intro Q
  refine ⟨projectivizationInProof M⁻¹ Q, ?_⟩
  rw [show projectivizationInProof M⁻¹ Q = Projectivization.mk F (((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).mulVec Q.rep)
      (zModNeZero_4 M⁻¹ Q.rep_nonzero) from rfl, projectivizationIdentity_2]
  conv_rhs => rw [← Q.mk_rep]
  exact (Projectivization.mk_eq_mk_iff _ _ _ _ _).2 ⟨1, by rw [one_smul, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]⟩

theorem liftConditionIff (hC : MatrixMulVecCondition_3) (hS : LiftConditionCondition) {δ : ℕ}
    {f g : MvPolynomialIsHomogeneousAlgebraic_2 F δ} {M : GL (Fin 2) F} (h : f.ClosedConditionDimCondition_2 g M) (P : Projectivization F (Fin 2 → F)) :
    g.LiftCondition_2 (projectivizationInProof M P).rep ↔ f.LiftCondition_2 P.rep := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F
    ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ P.rep) (zModNeZero_4 M P.rep_nonzero)
  unfold projectivizationInProof
  rw [← ha, Units.smul_def, hS F δ g _ _ a.ne_zero]
  exact hC F δ f g M h P.rep

end ArithmeticConditionCondition_68

open ArithmeticConditionCondition_68 in
theorem projectivizationLiftCondition : ArithmeticConditionCondition_68 := by
  intro hC hS F _ δ f g M B h
  have hsetImpl : {P : Projectivization F (Fin 2 → F) | g.LiftCondition_2 P.rep} =
      projectivizationInProof M '' {P | f.LiftCondition_2 P.rep} := by
    ext Q
    obtain ⟨P, rfl⟩ := surjectiveProjectivization M Q
    rw [Set.mem_ofPred_eq, (injectiveProjectivization M).mem_set_image, Set.mem_ofPred_eq]
    exact liftConditionIff hC hS h P
  unfold MvPolynomialIsHomogeneousAlgebraic_2.ProjectivizationLiftCondition
  rw [hsetImpl, (injectiveProjectivization M).encard_image]

end Arithmetic.PreperiodicPoints
