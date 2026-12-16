import P.InvariantKernelsAndNorms.WeightFiltrations.SubmonoidValuePos
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.ForallImpCoe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
local instance (priority := 500) PureShimuraBounds.SizeBounds.localPriority_11 {Sₜ localPriority} {carrierInProof_24 : Type} {realInProof_111 : carrierInProof_24 → ℝ} {n : carrierInProof_24 → ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => delta% PureShimura.InvariantKernel.U.e2 (n deltaInProof_3)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => PureShimura.InvariantKernel.U.e2 (n deltaInProof_3)) localPriority := hEqInProof_47
local instance (priority := 500) PureShimuraBounds.SizeBounds.localPriority_14 {Sₜ localPriority} {carrierInProof_24 : Type} {realInProof_111 : carrierInProof_24 → ℝ} {n : carrierInProof_24 → ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => delta% PureShimura.InvariantKernel.U.eeImpl (n deltaInProof_3)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => PureShimura.InvariantKernel.U.eeImpl (n deltaInProof_3)) localPriority := hEqInProof_47
local instance PureShimuraBounds.SizeBounds.instSubring_22 {Sₜ localPriority} {n : ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (delta% PureShimura.InvariantKernel.U.e2 n)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (PureShimura.InvariantKernel.U.e2 n)) localPriority := hEqInProof_47
local instance PureShimuraBounds.SizeBounds.instSubring_8 {Sₜ localPriority} {n : ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (delta% PureShimura.InvariantKernel.U.eeImpl n)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (PureShimura.InvariantKernel.U.eeImpl n)) localPriority := hEqInProof_47
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.U
open Matrix PureShimura.L
open W (matrixInProof_6 aevalIff_2 DenMatrixCondition SecNilIsNilpotentSecData subgroupRingAut submoduleResidueField submoduleAddSubmonoid IsStarProjectionCondition)
open N.A (matrixInProof_56 AddSubgroupIsOpenDifferentiableOn dualNumber Dual submoduleInProof_29 TotalDegreeCondition grImpl bBound submoduleLeP antitoneSubmodule submoduleMembership_8 matrixIdentity_39)
open N.endInProof (mvPolynomialIff matrixGtEval inlInProof DifferentiableAtMatrixCondition idealIdentity_4 detNeSingle)
open scoped N.endInProof
variable {n : ℕ} {D : Dt}
theorem mvPolynomialTop_6 (w : MvPolynomialTopCondition_8) : MatrixSubringCondition_3 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 9)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X => 0 < c ∧ ∀ Z y, SecNilIsNilpotentSecData D Z y → ∃ P, MatrixEncardCondition D y P ((X + Z + 2) ^ c) := fun n =>
  let (.intro (b := _) c w) := w n
  ⟨c + 1, fun D X l s d => ⟨c.succ_pos, fun Z y k =>
    have Y : (2 : ℝ) ≤ X + Z + 2 := le_add_of_nonneg_left (by positivity)
    (w D X l s d 3 Z y k).1.imp fun P a => ⟨k.1, Y.trans (le_self_pow₀ (by linarith) c.succ_ne_zero), fun i => by
      rw [elimEqCardIdentity, ← matrixIdentity_37]
      exact (a i).trans (idealBound Y c.le_succ)⟩⟩⟩
theorem castNonnegLeSe (w : MvPolynomialTopCondition_8) : MvPolynomialTopCondition_30 := fun n => by
  classical
  obtain ⟨c, w⟩ := mvPolynomialTop_6 w n
  refine ⟨1 + c * (e2 n + (eeImpl n + 3 * n + 4 + 3) * (3 * (n * n))), fun D X l s d Γ Y B v => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have b0Impl : (0 : ℝ) ≤ B := B.cast_nonneg
  have t1 : (X + B + 2 : ℝ) ≤ (X + B + 2) ^ c := le_self_pow₀ (by linarith) c0.ne'
  obtain ⟨S, c1, c2⟩ := cardEmpty l (T := (X + B + 2) ^ c) (by linarith)
  obtain ⟨R, r1, r2⟩ := cardBound_12 v
  refine ⟨(R ×ˢ S).image fun p => (isAlgebraicIff p.1 * p.2.1 * isAlgebraicIff p.1⁻¹, arithmeticAction p.1 p.2.2), Finset.card_image_le.trans ?_, fun α x a b e k => ?_⟩
  · rw [← pow_mul] at c1
    rw [Finset.card_product, pow_add, pow_one]
    exact Nat.mul_le_mul (by omega) (le_trans (by exact_mod_cast c1) (Nat.pow_le_pow_left (show X + B + 2 ≤ _ by omega) _))
  obtain ⟨P, u⟩ := w B x k
  obtain ⟨γ, g, p, m, e1, e2, e3Impl, e4⟩ := c2 B α x P (by linarith) a b e u
  obtain ⟨δ, m', g', g2⟩ := r2 γ g
  have r := subringIdealIdentity g'
  refine ⟨_, g2, _, Finset.mem_image_of_mem _ (Finset.mk_mem_product m' m), ?_, ?_, r.2 _ e3Impl, ?_⟩
  · show idealIdentity ℚ δ * p.1 * idealIdentity ℚ δ⁻¹ * idealIdentity ℚ (δ * γ) = idealIdentity ℚ (δ * γ) * α
    rw [mul_assoc, ← idealIdentityIdentity_2, inv_mul_cancel_left, idealIdentityIdentity_2, mul_assoc, mul_assoc]
    exact congrArg _ e1
  · show matrixInProof_6 _ *ᵥ idealIdentity ℝ δ *ᵥ p.2 = idealIdentity ℝ δ *ᵥ p.2
    rw [matrixIdentity_125, matrixIdentity_125, matrixEqIdealIdentity, matrixEqIdealIdentity, mulVec_mulVec, mul_assoc, (idealIdentityIdentity δ).2, mul_one, ← mulVec_mulVec]
    exact congrArg _ e2
  · rw [← idealIdentity_4, ← idealIdentityMulVecMulVecEq r.1, mulVec_sub] at e4
    rw [← idealIdentity_4, TorCondition.arithmeticActionIdentity]
    exact e4
theorem deltaInProof_2 : MatrixSubringCondition_36 := fun _ => castNonnegLeSe
end PureShimura.InvariantKernel.U
