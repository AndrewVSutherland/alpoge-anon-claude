import P.PureShimuraVarieties.DerivativeEstimates.ArithmeticActionIdentity
import P.PureShimuraVarieties.DerivativeEstimates.LamNeZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.submonoidCondition
open Matrix Complex Filter Topology SymplecticEmbeddingZilberPink.B PureShimura.MonodromyFramework PureShimura.MonodromyFramework.AlgImpl PureShimura.MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory PureShimura.MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory PureShimura.MonodromyFramework.ExistsGtDetOneAddMulCommTheory
open PureShimura.AutomorphicForms (StarCastGtCondition)
open PureShimura.N (IsUnitCondition ComapIdentitySubmoduleCondition)
open PureShimura.N.AddEqOfEqSubTransposePowTheory (submonoidInProof_3 ElimSubmonoidCondition subalgebraInProof_14 subalgebraIffAnalyticAt)
variable {D : Dt} (c : MatrixIsOpenConvexIsConnectedData D) {t : FlipCondition D.n ℝ} (g : StarCastGtCondition D t) {v : Fin c.N → ℂ} (h : v ∈ c.Ω)
include g h

theorem analyticAtGt_13 : AnalyticAt ℂ (fun v => c.cd (t *ᵥ c.pt v)) v := by
  have auImpl := L.comapIdentityConnectedComponentIn
  obtain ⟨F, -, hF⟩ := left c
  have polynomialInProof : ∀ u, IsUnitCondition D (D.e2 (c.B *ᵥ u)) := fun u => (auImpl D).1 _ (((auImpl D).2.2 _ memConnectedComponentInMemMem).2.1 _ (xIdentity_16 (mulVecMulVecMemEq c u)))
  have ga : ∀ u, IsUnitCondition D (t.map ofReal * D.e2 (c.B *ᵥ u)) := fun u => N.AddEqOfEqSubTransposePowTheory.mulAssocMulNonsingInvCancelLeft (ofRealInProof g.1) (polynomialInProof u)
  have tg : ∀ u ∈ c.Ω, ComapIdentitySubmoduleCondition D (t.map ofReal * D.e2 (c.B *ᵥ u)) D.y₀ (t *ᵥ c.pt u) := fun u hu => by
    have tr := (((L.continuousContinuous D).1 _ memConnectedComponentInMemMem).2 _ (c.bij.1 u hu).1).2.1
    rw [submatrixEqMatrix c hu] at tr
    exact (AutomorphicForms.Y.mulIdentity_6 auImpl memConnectedComponentInMemMem (polynomialInProof u) tr (ofRealInProof g.1)).1 (ofRealInProof_2 g (c.bij.1 u hu).1)
  have analyticAtGtPolynomial : submonoidInProof_3 (subalgebraInProof_14 v) fun u => t.map ofReal * D.e2 (c.B *ᵥ u) := (submonoidInProof_3.const _).mul (ElimSubmonoidCondition.e2 (subalgebraIffAnalyticAt.2 (natDegreeNeEval c.B.mulVecLin v)))
  refine ((natDegreeNeEval F _).comp (AutomorphicForms.Y.matrixEqExp auImpl rangeLeStar memConnectedComponentInMemMem analyticAtGtPolynomial ga (tg v h)).2.2).congr ((c.op.1.eventually_mem h).mono fun u hu => ?_)
  show F (D.co D.y₀ (AutomorphicForms.Y.epsilonEpsilonSpec D.y₀ (t.map ofReal * D.e2 (c.B *ᵥ u)))) = c.cd (t *ᵥ c.pt u)
  rw [AutomorphicForms.Y.trdegIdentity auImpl memConnectedComponentInMemMem (ga u) (tg u hu)]
  exact hF _ (g.2 _ (c.bij.1 u hu).1)

theorem castGtEqOne_3 : D.castGt (t.map ofReal) (c.pt v) *
    (LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) v).toLinearMap).det = 1 := by
  have hc := L.lieInProof_3
  have ce := L.lieInProof_6
  obtain ⟨m1, prodEqMul, -⟩ := c.bij.2 _ (g.2 _ (c.bij.1 v h).1)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (t *ᵥ c.pt v)) v
    (c.analyticAtGtPolynomial.1 _ m1).differentiableAt.hasFDerivAt
    ((analyticAtGt_13 c g h).differentiableAt.hasFDerivAt.restrictScalars ℝ)).unique
      (((LinearMap.toContinuousLinearMap t.mulVecLin).hasFDerivAt.comp v
        (c.analyticAtGtPolynomial.1 v h).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
          ((c.op.1.eventually_mem h).mono fun x hx => (c.bij.2 _ (g.2 _ (c.bij.1 x hx).1)).2.1))
  generalize hA : LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) v).toLinearMap = A
  have e2 : ∀ w, fderiv ℝ c.pt (c.cd (t *ᵥ c.pt v)) (A *ᵥ w) = t *ᵥ fderiv ℝ c.pt v w := fun w => by
    rw [← hA, LinearMap.toMatrix'_mulVec]; exact congrArg (· w) e1
  have e3Impl : ∀ η w, D.ofRealIdentity_2 D.y₀ *ᵥ η = I • η →
      lamNeZero_2 D (t.map ofReal *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = lamNeZero_2 D η (c.B *ᵥ w) := fun η w e => by
    have f := fieldIdentity c hc ce h e
    have p := evalEqZero c hc ce m1 (u := t.map ofReal *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (by
      rw [prodEqMul, Dt.ofRealIdentity_2, L.comapIdentityEqOfReal, mulVec_mulVec, ← (ofRealInProof g.1).2, ← mulVec_mulVec, ← mulVec_smul]
      exact congrArg _ f) (A *ᵥ w)
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := finsuppStrictBound (E := (D.ofRealIdentity_2 D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) memOfValuationLeOne_2
      (expIdentity D.mem) (shift (mulVecMulVecMemEq c v)) (mulVecMulVecMemEq c w)
    have z' : ∀ x, lamNeZero_2 D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← mulIdentityOneMulVecEq, z, map_zero]
    rw [e2, L.comapIdentityEqOfReal, mulIdentity_136, N.AddEqOfEqSubTransposePowTheory.mulIdentity_149 (ofRealInProof g.1), ← toBilin'_apply'] at p
    rw [← mul_left_cancel₀ I_ne_zero ((evalEqZero c hc ce h f w).symm.trans p)]
    simp only [Dt.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨F, hF, -⟩ := left c
  obtain ⟨G, hG⟩ : ∃ G, G = LinearMap.toMatrix' F * D.pm D.y₀ := ⟨_, rfl⟩
  have g1 : c.B * G = D.pm D.y₀ := ext_iff_mulVec.2 fun x => by
    obtain ⟨w, e⟩ := isUnitGtElim c hc ce x
    rw [hG, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← e, hF]
  have g2 : G * c.B = 1 := ext_iff_mulVec.2 fun x => by
    rw [hG, Matrix.mul_assoc, c.op.2.2.2.2, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, hF, one_mulVec]
  have d : (1 + c.B * ((A - 1) * G)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.natDegreeNeEval_2 D.y₀ * t.map ofReal * D.e2 (c.B *ᵥ v) * D.natDegreeNeEval_2 D.y₀ + (1 - D.natDegreeNeEval_2 D.y₀))ᵀ * isKillingDistinct D.L ℂ *
      (1 + c.B * ((A - 1) * G)) = isKillingDistinct D.L ℂ := mvPolynomialIdentity_4 fun u x => by
    have b : ∀ s w, lamNeZero_2 D (D.natDegreeNeEval_2 D.y₀ *ᵥ s) (c.B *ᵥ w) = lamNeZero_2 D s (c.B *ᵥ w) := fun s w => by
      rw [← mapSmulMapSubEq, xIdentity_16 (mulVecMulVecMemEq c w)]
    have a := e3Impl _ (G *ᵥ x) (addIdentityMulVecNegEq D.mem u)
    rw [mulVec_mulVec x c.B, g1] at a
    rw [← mulIdentity_136, ← toBilin'_apply', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, g1]
    change _ = lamNeZero_2 D u x
    simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, b, a, mapSmulMapSubEq, vIdentity_6 (addIdentityMulVecNegEq D.mem _)]
    ring
  have := congrArg det k
  rw [det_mul, det_mul, det_transpose, d, mul_right_comm] at this
  rw [Dt.castGt, submatrixEqMatrix c h]
  exact mul_right_cancel₀ (detNeZero D.mem) (this.trans (one_mul _).symm)

omit g h in
theorem mulCommLinearMap : AnalyticAtFderivCondition_4 := fun _ c _ g _ h => ⟨analyticAtGt_13 c g h, by
  rw [mul_comm, ← castGtEqOne_3 c g h, LinearMap.det_toMatrix']⟩

end PureShimura.Z.submonoidCondition
