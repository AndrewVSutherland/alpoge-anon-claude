import P.InvariantKernelsAndNorms.WeightFiltrations.TrdegGeneralTypeCondition
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.ForallImpCoe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.H
open Matrix Complex Filter Topology
open W (idealEqLog matrixInProof_6 aevalIff_2 DenMatrixCondition SecNilIsNilpotentSecData subgroupRingAut)
open AutomorphicForms (cardEqT kroneckerMapEqTrace adjoinEqA BasisAevalIdentityCondition StarCastGtCondition Bd LinearIndependentEvalCondition)
open N (IsUnitCondition ComapIdentitySubmoduleCondition)
open N.AddEqOfEqSubTransposePowTheory (submonoidInProof_3 ElimSubmonoidCondition subalgebraInProof_14 subalgebraIffAnalyticAt)
open AutomorphicForms.Y (epsilonEpsilonSpec epsilonSpecOfReal matrixEqExp trdegIdentity mulIdentity_6 subringExt_2 castGtIdentity_2 oneIdentity_12 castGtMembership_2 yIdentity_3 analyticAtGt gam)
open AutomorphicForms.P (valuationSubringValuation mulEqArithmeticAction mvPolynomialEqSum)
open U
open scoped N.endInProof
open AutomorphicForms.P (renameEqCoeff ringHomEqSupport E chartMulIdentity continuousInProof_5 continuousComapIdentity continuousInProof_10)
variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ}
variable (hy : y ∈ D.X)
include hy
variable {a : D.IsCompactIndLinearIndependentYData} {c : MatrixMvPolynomialCondition a.m ℝ}
omit hy
theorem castNonnegSuccLeSucc : MvPolynomialTopCondition_126 := fun n => ⟨2048 * (n + 1) ^ 4, by positivity, fun D l a j s y hy s0 h => by
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have n1 : (D.n : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ l
  push_cast at h
  rw [matrixIdentity_37] at h
  generalize (n : ℝ) + 1 = ν at h n1
  have hValuePos_28 : 0 < ν := by linarith
  have R : 2 * s ≤ 8 * ν * s := by nlinarith
  have T := distBoundContinuousMem hy (a := a) (c := Pi.single j 1) (convex_halfSpace_im_gt (-(8 * ν * s))).isPreconnected
    (show -(8 * ν * s) < 0 by linarith) fun ζ (m : -(8 * ν * s) < ζ.im) => (le_total 0 ζ.im).elim
      (fun k => (elimPos_4 hy (singleNonneg j) _ (by simpa using k)).elim fun _ t => valueNeZero_69 hy t) fun k => by
        rw [← norm_ne_zero_iff, normEqDet hy, G, subringExtEqMatrix, singleEqCardIdentity, show (I * (2 * ζ.im : ℝ)) • comapIdentity (cardIdentity_2 (a.N j)) =
          (2 * I) • comapIdentity (ζ.im • cardIdentity_2 (a.N j)) from funext fun i => by simp only [comapIdentity, Pi.smul_apply, smul_eq_mul]; push_cast; ring]
        refine mul_ne_zero (valuePos_19 hy).ne' (norm_ne_zero_iff.2 (comapIdentityNeZero hy n1 ?_))
        have := mul_le_mul_of_nonneg_right (show ζ.im ^ 2 ≤ (8 * ν * s) ^ 2 by nlinarith)
          (mul_nonneg (sq_nonneg ν) ((addBound_2 hy).valueNonneg_12 (cardIdentity_2 (a.N j))))
        rw [N.A.matrixIdentity_39]
        linarith
  have T' : ∀ z : ℂ, -2 * s < z.im → _ := fun z m => epsilonSpecOfReal (T z (show -(8 * ν * s) < z.im by linarith))
  refine ⟨fun z => epsilonEpsilonSpec y (G a (Pi.single j 1) z), fun t => ‖MatrixRootCondition a (Pi.single j 1) y (I * (2 * t : ℝ))‖ / cardEqT D y,
    (tendstoGtSingle hy j).atTop_div_const (valuePos_19 hy), ?_, fun f hf z m => (analyticAtGt_16 hy (T' z m) hf).differentiableAt.differentiableWithinAt,
    fun z m => ⟨(singleEqSubringExt a j z).subst (motive := fun g => ComapIdentitySubmoduleCondition D g y _) (T' z m), by
      rw [← singleEqSubringExt, c3Impl hy (T' z m), div_mul_cancel₀ _ (valuePos_19 hy).ne']⟩⟩
  obtain ⟨δ, δ0, e⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ν = 1 / 4 := ⟨1 / (4 * ν), by positivity, by field_simp⟩
  have naturalInProof_38 : δ ≤ 1 := by nlinarith
  have k := normBoundInProof_29 hy T (u := 0) (v := I * (2 * -s : ℝ)) (t := 1 + -δ) (by linarith) (by linarith) fun r m => by
    have m : r.im ≤ -(8 * ν * s) := not_lt.1 m
    have k1Impl := norm_sub_norm_le r (I * (2 * -s : ℝ))
    have k2Impl := mul_le_mul_of_nonneg_left (((le_neg.1 m).trans (neg_le_abs _)).trans (abs_im_le_norm r)) δ0.le
    rw [norm_mul, norm_I, norm_real, Real.norm_of_nonpos (by linarith), norm_sub_rev] at k1Impl
    rw [zero_sub, norm_neg]
    linarith [congrArg (· * s) e]
  rw [normIdentity_24] at k
  refine (le_div_iff₀ (valuePos_19 hy)).2 (le_trans (mul_le_mul_of_nonneg_right (le_trans ?_ (one_add_mul_le_pow (by linarith) _))
    (valuePos_19 hy).le) k)
  push_cast
  nlinarith⟩
end PureShimura.InvariantKernel.H
