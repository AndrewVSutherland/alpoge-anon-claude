import P.InvariantKernelsAndNorms.InvariantDistanceBounds.ToAffinePoint
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.ForallImpCoe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.J
open Matrix Complex Filter Topology Metric SymplecticEmbeddingZilberPink.B PureShimura.AutomorphicForms PureShimura.AutomorphicForms.P PureShimura.AdelicGaloisAction.Ab PureShimura.HeckeWronskians.P
open PureShimura.W (pderivEqTotalDegree existsFderivContDiff Int AlgebraicIndependentIntermediate IsStarProjectionCondition PrimeMatrixCondition TrdegOverCondition_2 BsImpl RankMatrixCondition idealEqLog SecNilIsNilpotentSecData submoduleResidueField subgroupRingAut idealMvPolynomial_8 PolynomialEvalCondition aevalIff_2 matrixInProof_6 DenMatrixCondition)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.AdelicGaloisAction.EvalZeroDenseComplSingletonTheory (jt evalMemCard)
open PureShimura.N.AddEqOfEqSubTransposePowTheory (subalgebraInProof_14)
open MvPolynomial (eval aeval IsHomogeneous)
section
variable {N m : ℕ} (l : Fin m → (Fin N → ℂ) → ℂ)
end
variable {D : Dt} {M w : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} (c : MatrixIsOpenConvexIsConnectedData D)
omit c in
theorem starIdentityAddBound (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (fr : Lie.MatrixIsHomogeneousCondition) (lv : F.CanonicalHeightsImpl) (cn : BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (finsuppAntidiagIffDegree : MonodromyFramework.CharZeroCardCondition)
    (matrixInProof_30 : IsCompactIsOpenCondition) (comapIffValuation : IntermediateFieldAdjoinCondition.SubMembershipArithmeticAction) (subIsSymm : MatrixSubmoduleCondition_2) (wz : AdelicGaloisAction.MinpolyIdentityPderivDivisibility) (he : IsOpenConvexCondition_3) (boundedDegreePolynomial : SubringBaseCondition) (dg : IsOpenConvexCondition_4) (starIdentity_2 : MvPolynomialTopCondition_88) : MvPolynomialTopCondition_64 := fun n => by
  obtain ⟨c₁, -, H⟩ := starIdentity_2 n
  refine ⟨c₁ * (2 * ((n + 1) * (4 * n + 1)) + 1), fun D _ hn _ _ M w s p d finsuppStrictBound fs h k hk y hy g rationalPointAlgebraicNumbersMem => ?_⟩
  obtain ⟨c, -⟩ := addBound_2 D
  obtain ⟨i₀, n0⟩ := Function.ne_iff.1 (valueNeZero_33 boundedDegreePolynomial p d h hy)
  obtain ⟨μ, hμ⟩ := analyticAtEqSum c hc ce finsuppAntidiagIffDegree boundedDegreePolynomial wz he p d finsuppStrictBound (fun i => (fs i).1.1) h hy n0
  obtain ⟨oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4⟩ := isOpenMemSubringIdentity c hy
  obtain ⟨G, g1, g2, continuousLinearMapInProof⟩ := dg _ _ ((4 * n + 1) * w) _ μ _ oneMemPow powBoundInProof oneBound mulBoundInProof_4 (by positivity) (fun i => by
    have f : D.subringInProof_4 M w fun x => s y i₀ * s x i - s y i * s x i₀ := ⟨(subalgebraInProof_6 D).sub_mem ((subalgebraInProof_6 D).smul_mem (fs i).1 _)
      ((subalgebraInProof_6 D).smul_mem (fs i₀).1 _), fun γ a x b => by simp only [(fs _).2 γ a x b]; ring⟩
    obtain ⟨C, q⟩ := matrixEqFinitePlace ch auImpl cn matrixInProof_30 comapIffValuation subIsSymm p d f
    exact submoduleCompletionSubringIdentity c hc ce hy f.1.1 (C := |C|) fun x m => (q x m).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_right₀ (logBound_2 x) (Nat.mul_le_mul_right _ (by omega))) (by positivity) (abs_nonneg C))) hμ
  obtain ⟨C, hC⟩ := zIdentity_22 c hy (MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.idealMembership c hc ce fr) g1
  have mG : existsCastSubmatrix y c G ∈ subalgebraInProof_6 D := ⟨pullIffFunProp c g1.1, C, _, hC⟩
  have instLogDetMax := (subringIffValuation c finsuppAntidiagIffDegree hy g1.1).differentiableAt
  have subRightInProof := ((subringIffValuation c finsuppAntidiagIffDegree hy (differentiableOnSubringIdentity c rationalPointAlgebraicNumbersMem)).differentiableAt.fun_mul ((instLogDetMax.fun_pow 2).fun_inv (pow_ne_zero 2 g2))).hasFDerivAt
  generalize fderiv ℂ (fun z => natDegreeEqQ y c g z * (G z ^ 2)⁻¹) 0 = a at subRightInProof
  have dA : Differentiable ℂ fun z => natDegreeEqQ y c g 0 * (G 0 ^ 2)⁻¹ + a z := by fun_prop
  obtain ⟨C', hC'⟩ := oneBound.isCompact_closure.exists_bound_of_continuousOn dA.continuous.continuousOn
  replace hC' := fun x m => hC' _ (subset_closure (subringIdentityIdentity_11 c (x := x) (f := 0) m).1)
  have iterateAttributeLe : existsCastSubmatrix y c (fun z => natDegreeEqQ y c g 0 * (G 0 ^ 2)⁻¹ + a z) ∈ subalgebraInProof_6 D :=
    ⟨pullIffFunProp c dA.differentiableOn, C', 0, fun x m => (hC' x m).trans_eq (by simp)⟩
  have hA := fun z m => bijAddSubCancelLeftEq c (y := y) (G := fun z => natDegreeEqQ y c g 0 * (G 0 ^ 2)⁻¹ + a z) (z := z) m
  change ∀ x ∈ D.X, ‖existsCastSubmatrix y c (fun z => natDegreeEqQ y c g 0 * (G 0 ^ 2)⁻¹ + a z) x‖ ≤ C' at hC'
  generalize existsCastSubmatrix y c (fun z => natDegreeEqQ y c g 0 * (G 0 ^ 2)⁻¹ + a z) = A at iterateAttributeLe hA hC'
  have heightLeExp := mul_mem (_root_.pow_mem mG 2) iterateAttributeLe
  obtain ⟨f1, f2, f3Impl⟩ := H D hn M ((existsFderivContDiff D + 1) * ((4 * n + 1) * w) * 2) k _ (C ^ 2 * C') p d heightLeExp.1 (fun x m => by
    rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, pow_mul, mul_right_comm, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC x m) 2) (hC' x m) (norm_nonneg _) (sq_nonneg _)) (le_trans (by
      have : existsFderivContDiff D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
      rw [mul_assoc c₁]
      exact Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_right ((4 * n + 1) * w) this])) hk)
  have z0 : ∀ x ∈ D.X, SiegelModularVarieties.IdealIndRenameBindData (s x) (s y) → ∀ γ ∈ D.subMembership M, arithmeticAction γ x ≠ y → existsCastSubmatrix y c G (arithmeticAction γ x) = 0 := fun x m ⟨t, _, e⟩ γ i q => by
    have m' := arithmeticActionMembership (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg i) m
    refine continuousLinearMapInProof _ (subringIdentityIdentity_11 c (f := 0) m').1 (fun z => q ?_) fun j => ?_
    · rw [← (c.bij.2 _ m').2.1, sub_eq_zero.1 z, (c.bij.2 y hy).2.1]
    · rw [(subringIdentityIdentity_11 c m').2, show s (arithmeticAction γ x) j = _ from (fs j).2 γ i x m, show s (arithmeticAction γ x) i₀ = _ from (fs i₀).2 γ i x m, e]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
  have z1Impl : ∀ γ : D.subMembership M, γ ≠ 1 → existsCastSubmatrix y c G (arithmeticAction γ y) = 0 := fun γ q =>
    z0 y hy ⟨1, one_ne_zero, (one_smul _ _).symm⟩ γ γ.2 fun e => q (vEqAlgebraicIndependent lv d hy γ e)
  have s1 : ∀ f, ∀ x ∈ D.X, AutomorphicForms.idealInProof D 1 k f x = f x := fun f x m => by
    rw [AutomorphicForms.idealInProof, arithmeticActionEqEval, show adjoinEqA D 1 = 1 from idealIdentityEqOne, castGtEqOne cn m, one_pow, div_one]
  have analyticAtInProof : ∀ f, natDegreeEqQ y c f 0 = f y := fun f => sub_self (c.cd y) ▸ (subringIdentityIdentity_11 c hy).2
  refine ⟨_, f1, f2, ?_, fun v e => ?_, fun x m q => or_iff_not_imp_right.2 fun r => ?_⟩
  · refine ((tsum_eq_single 1 fun γ q => by simp [z1Impl γ q]).trans (s1 _ y hy)).trans ?_
    rw [Pi.mul_apply, Pi.pow_apply, ← analyticAtInProof A, hA _ mulBoundInProof_4, existsCastSubmatrix, sub_self, map_zero, add_zero, analyticAtInProof]
    field_simp
  · obtain ⟨u, rfl⟩ : ∃ u, c.B *ᵥ u = v := e ▸ MonodromyFramework.ExistsGtDetOneAddMulCommTheory.isUnitGtElim c hc ce v
    have smImpl := fun γ : D.subMembership M => fun f m => ((addBoundIdeal cn addBound_2 lv D).2.2 γ k f (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg γ.2)).1 m
    have fd : ∀ f, D.OpensDifferentiableAtToMulData f → pderivEqTotalDegree D (c.B *ᵥ u) f y = fderiv ℂ (natDegreeEqQ y c f) 0 u := fun f o => by rw [colEqFderiv c o hy, fderivIdentity_16]
    have differentiableOnGtEval := fun f (o : D.OpensDifferentiableAtToMulData f) => (subringIffValuation c finsuppAntidiagIffDegree hy (differentiableOnSubringIdentity c o)).differentiableAt.hasFDerivAt
    refine ((f3Impl y hy _ e).unique (hasSum_single 1 fun γ q => ?_)).trans ?_
    · rw [fd _ (smImpl γ _ heightLeExp).1, (((differentiableOnGtEval _ (arithmeticActionMembership_2 c (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg γ.2) mG).1).pow 2).fun_mul (differentiableOnGtEval _ (smImpl γ _ iterateAttributeLe).1)
        |>.congr_of_eventuallyEq (.of_forall fun z => mul_div_assoc _ _ _) : HasFDerivAt (natDegreeEqQ y c (AutomorphicForms.idealInProof D γ k (existsCastSubmatrix y c G ^ 2 * A))) _ 0).fderiv,
        analyticAtInProof, z1Impl γ q]
      simp
    rw [fd _ (smImpl 1 _ heightLeExp).1, fd _ rationalPointAlgebraicNumbersMem, ((instLogDetMax.hasFDerivAt.pow 2).fun_mul subRightInProof |>.congr_of_eventuallyEq
      ((instLogDetMax.continuousAt.eventually_ne g2).mono fun z q => by field_simp) : HasFDerivAt (natDegreeEqQ y c g) _ 0).fderiv,
      ((instLogDetMax.hasFDerivAt.pow 2).fun_mul (a.hasFDerivAt.const_add (natDegreeEqQ y c g 0 * (G 0 ^ 2)⁻¹)) |>.congr_of_eventuallyEq
        ((oneMemPow.eventually_mem mulBoundInProof_4).mono fun z m => (s1 _ _ (c.bij.1 _ m).1).trans (congrArg₂ (· ^ 2 * ·) (bijAddSubCancelLeftEq c m) (hA z m))) :
          HasFDerivAt (natDegreeEqQ y c (AutomorphicForms.idealInProof D (1 : D.subMembership M) k (existsCastSubmatrix y c G ^ 2 * A))) _ 0).fderiv, map_zero, add_zero]
  · refine (tsum_congr fun γ => ?_).trans tsum_zero
    simp [z0 x m q γ γ.2 fun e => r ⟨γ⁻¹, inv_mem γ.2, by rw [← e, ← arithmeticActionIdentity, inv_mul_cancel, arithmeticActionEqEval]⟩]
end PureShimura.InvariantKernel.J
