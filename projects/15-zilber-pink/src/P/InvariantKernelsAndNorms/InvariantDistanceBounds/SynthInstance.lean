import P.InvariantKernelsAndNorms.WeightFiltrations.SpanIdentityMatrix
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.ForallImpCoe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.U
open Matrix PureShimura.L
open W (matrixInProof_6 aevalIff_2 DenMatrixCondition SecNilIsNilpotentSecData subgroupRingAut submoduleResidueField submoduleAddSubmonoid IsStarProjectionCondition)
open N.A (matrixInProof_56 AddSubgroupIsOpenDifferentiableOn dualNumber Dual submoduleInProof_29 TotalDegreeCondition grImpl bBound submoduleLeP antitoneSubmodule submoduleMembership_8 matrixIdentity_39)
open N.endInProof (mvPolynomialIff matrixGtEval inlInProof DifferentiableAtMatrixCondition idealIdentity_4 detNeSingle)
open scoped N.endInProof
variable {D : Dt} {T C : ℕ} {x y h : MatrixMvPolynomialCondition D.n ℝ} {t : FlipCondition D.n ℚ}
theorem synthInstanceInProof_2 : MvPolynomialTopCondition_140 := fun _ => ⟨3, by norm_num, fun _ _ _ _ _ _ _ _ c s a => matrixEqH c s a.1⟩
theorem leAddRightSubringMatrix (u : MatrixSubringCondition_9) : MvPolynomialTopCondition_13 := fun n => by
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u 3 n
  refine ⟨1 + c + n + 1 + 1, fun D X l s d B t y a ⟨q, q0, q1Impl, totalDegreeIffEval⟩ m => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D (X + B) l s (d.trans (by exact_mod_cast Nat.le_add_right X B)) l
  obtain ⟨T, -, t1, t2, x, h, S⟩ := u y m.1
  have r := (subringMatrix_3 a).1
  have e := matrixEqH le_rfl S r ⟨q, q0, by omega, totalDegreeIffEval⟩ m.2
  obtain ⟨P, b, ψ, -, K, eyImpl⟩ := elimEqInl S
  refine ⟨x, ⟨K.1, ?_⟩, K.maximalIdealIdentity (by exact_mod_cast t2.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun Z k => ?_⟩
  · have := inlIdentity_25 (h := -h) r (by rw [mulVec_neg, e]) m.2
    rwa [eyImpl, pNeNatDegree_2] at this
  have p : (0 : ℝ) ≤ X + B := by positivity
  have z : (0 : ℝ) ≤ Z := Z.cast_nonneg
  have Y : (2 : ℝ) ≤ X + B + Z + 2 := by linarith
  have t3Impl : (T : ℝ) ≤ (X + B + Z + 2) ^ c := by exact_mod_cast t2.trans (Nat.pow_le_pow_left (by omega) c)
  have k1Impl := (impCastLe S k y).trans (forallFinTwoSignIdentityMap Y (forallFinTwoSignIdentityMap Y (i := 1) (by rw [pow_one]; linarith) t3Impl T.cast_nonneg)
    ((negMulNegMulAssocLe (yMemPts m.1)).trans (powBoundInProof_40 l Y)) ((addBound_2 m.1).valueNonneg_12 _))
  have k2Impl := linearMapAddApply Y k1Impl (((negMulNegMulAssocLe (yMemPts K.1)).trans (powBoundInProof_40 l Y)).trans (idealBound Y (by omega)))
  rw [derivLogDeriv, matrixIdentity_37]
  linarith [linearMapAddApply Y k2Impl k2Impl, (addBound_2 K.1).matrixGt_4 y x]
theorem synthInstanceInProof : MvPolynomialTopCondition_134 := fun _ u _ => leAddRightSubringMatrix u
end PureShimura.InvariantKernel.U
