module
public import P.ThetaIntegralModels.SiegelModularForms.SubalgebraOpensElim

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SpecialLinearGroupData

open Matrix Complex MvPolynomial

variable {g M : ℕ}

private theorem powBoundInProof_1525 (g : ℕ) : 2 ^ g ≤ factorialInProof_67 g := by
  unfold factorialInProof_67
  refine le_trans (Nat.pow_le_pow_right two_pos ?_) (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))

private theorem powBoundInProof_1773 (g : ℕ) : 2 ^ g ≤ factorialInProof_69 g := by
  unfold factorialInProof_69
  refine le_trans (Nat.pow_le_pow_right two_pos ?_) (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))

theorem powGt_61 (hM : 0 < M) {C : ℕ} (hvan : SubalgebraOpensPreimageCondition g M C) (hC : 1 ≤ C)
    (a : CharZeroDerivationRankGermData g M) :
    FrameMatrixCondition_2 (arithmeticAllDegreesForm_5 g M 1 (2 ^ g) 0 C 1) M 1 fun τ => expInProof M τ a := by
  refine subalgebraOpensElim hM hvan hC le_rfl le_rfl one_pos _ (expInProof_5 M a) (fun κ => expInProof_71 κ a)
    (expMembership_3 M a) (fun x => by rw [expEqMatrix, pow_one]) (fun Γ => ?_)
    fun κ => (expInProof_67 hM (κ.1 a)).smulSubfield hM _
  rw [preimageEqExp hM, Nat.cast_one, one_smul]

theorem powGt_35 (hM : 0 < M) {C : ℕ} (hvan : SubalgebraOpensPreimageCondition g M C) (hC : 1 ≤ C)
    (f : Frame g M) :
    FrameMatrixCondition_2 (arithmeticAllDegreesForm_5 g M (arithmeticAbelianHeights_23 g) (factorialInProof_67 g) (arithmeticAbelianHeights_25 g) C (M ^ (2 * evalSubmoduleSubfield g))) M (arithmeticAbelianHeights_2 g)
      fun τ => genFinsuppMembership M τ f := by
  refine subalgebraOpensElim (k := arithmeticAbelianHeights_2 g) hM hvan hC (by unfold arithmeticAbelianHeights_2; omega) (powBoundInProof_1525 g)
    (pow_pos hM _) _ (subalgebraOpens_3 M f) (fun κ => ((M : ℂ) ^ (2 * evalSubmoduleSubfield g)) • frameInProof_59 κ f)
    (subalgebraOpensMembership M f) (subalgebraOpensEqMatrix M f) (fun Γ => ?_) fun κ => ?_
  · rw [map_smul, preimageIdentity_2 hM, Nat.cast_pow]
  · rw [frameInProof_59, smul_comm]
    exact (factorialSubalgebraOpens hM (κ.1 ∘ f)).smulSubfield hM _

theorem powGtMatrixDet (hM : 0 < M) {C : ℕ} (hvan : SubalgebraOpensPreimageCondition g M C) (hC : 1 ≤ C)
    (E : Fin g → CharZeroDerivationRankGermData g M) :
    FrameMatrixCondition_2 (arithmeticAllDegreesForm_5 g M (g + 2) (factorialInProof_69 g) (arithmeticAbelianHeights_27 g) C (M ^ g)) M (g + 2)
      fun τ => matrixDet_5 M τ E := by
  refine subalgebraOpensElim hM hvan hC (by omega) (powBoundInProof_1773 g) (pow_pos hM _) _ (subalgebraOpens_4 M E)
    (fun κ => ((M : ℂ) ^ g) • subalgebraOpens_33 κ E) (subalgebraOpensMembership_2 M E) (subalgebraOpensEqMatrixDet M E)
    (fun Γ => ?_) fun κ => ?_
  · rw [map_smul, preimageIdentity_3 hM, Nat.cast_pow]
  · rw [subalgebraOpens_33, smul_comm]
    exact (subalgebraOpens_31 hM (κ.1 ∘ E)).smulSubfield hM _

end Arithmetic.AbelianHeights.SpecialLinearGroupData
