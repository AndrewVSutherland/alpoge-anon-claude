import P.PureShimuraVarieties.DerivativeEstimates.ArithmeticActionIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.submonoidCondition
open Matrix Complex Filter Topology Metric PureShimura.L
open PureShimura.N (IsUnitCondition ComapIdentitySubmoduleCondition)
open PureShimura.AutomorphicForms (StarCastGtCondition cardEqT)
open PureShimura.AutomorphicForms.Y PureShimura.N.AddEqOfEqSubTransposePowTheory
open PureShimura.AutomorphicForms.P (mvPolynomialEqSum)
variable {D : Dt}

theorem distBound_4 (a b c : ℂ) : HasDerivAt (fun ζ : ℂ => a + ζ * b + ζ * ζ * c) b 0 :=
  ((((hasDerivAt_id' (0 : ℂ)).mul_const b).const_add a).add
    (((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' (0 : ℂ))).mul_const c)).congr_deriv (by simp)
theorem hasDerivAtGt_4 (Z : MatrixMvPolynomialCondition D.n ℂ) : HasDerivAt (fun (ζ : ℂ) i j => D.e2 (ζ • Z) i j) (fun i j => ad D.L ℂ Z i j) 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
    have : (fun ζ : ℂ => D.e2 (ζ • Z) i j) =
        fun ζ => (1 : FlipCondition D.n ℂ) i j + ζ * ad D.L ℂ Z i j + ζ * ζ * (2⁻¹ * (ad D.L ℂ Z ^ 2) i j) := funext fun ζ => by
      rw [Dt.e2, L.matrixMapSmulEq, smul_pow]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    show HasDerivAt (fun ζ : ℂ => D.e2 (ζ • Z) i j) (ad D.L ℂ Z i j) 0
    rw [this]
    exact distBound_4 _ _ _
theorem oneLeFderiv {C t : ℝ} (cbImpl : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ C) {Z : MatrixMvPolynomialCondition D.n ℂ} (h3 : ad D.L ℂ Z ^ 3 = 0) (t0 : 0 < t)
    (h : ∀ ζ ∈ ball (0 : ℂ) t, ∃ p, ComapIdentitySubmoduleCondition D (D.e2 (ζ • Z)) D.y₀ p) : ‖D.pm D.y₀ *ᵥ Z‖ ≤ C / t := by
  have auImpl := comapIdentityConnectedComponentIn
  have ga : ∀ ζ : ℂ, IsUnitCondition D (D.e2 (ζ • Z)) := fun ζ => (auImpl D).1 _ (by rw [L.matrixMapSmulEq, smul_pow, h3, smul_zero])
  have analyticAtGtPolynomial : ∀ p : ℂ, submonoidInProof_3 (subalgebraInProof_14 p) fun ζ : ℂ => D.e2 (ζ • Z) := fun p => ElimSubmonoidCondition.e2 (subalgebraIffAnalyticAt.2 (analyticAt_id.smul analyticAt_const))
  obtain ⟨φ, hφ⟩ : ∃ φ : ℂ → MatrixMvPolynomialCondition D.n ℂ, φ = fun ζ => D.co D.y₀ (epsilonEpsilonSpec D.y₀ (D.e2 (ζ • Z))) := ⟨_, rfl⟩
  have d : DifferentiableOn ℂ φ (ball 0 t) := fun ζ hζ => by
    rw [hφ]; exact (matrixEqExp auImpl rangeLeStar mvPolynomialEqSum (analyticAtGtPolynomial ζ) ga (epsilonSpecOfReal (h ζ hζ))).2.2.differentiableAt.differentiableWithinAt
  have EvalEvalCondition : D.e2 ((0 : ℂ) • Z) = 1 := by rw [zero_smul, oneIdentity_12]
  have toOverBaseChange : φ 0 = 0 := by rw [congrFun hφ 0, EvalEvalCondition, trdegIdentity auImpl mvPolynomialEqSum mulOneOneMulVec (grindInProof mvPolynomialEqSum), coeffEqZero]
  have b := norm_deriv_le_div_of_mapsTo_ball d (R₂ := C) (fun ζ hζ => by
    rw [toOverBaseChange, mem_closedBall_zero_iff, congrFun hφ ζ]; exact cbImpl _ (epsilonSpecOfReal (h ζ hζ)).1) t0
  obtain ⟨Φ, analyticAtInProof_2, fderivInProof_4, k⟩ := rangeLeStar D _ mvPolynomialEqSum _ mvPolynomialEqSum
  have submonoidInProof : (fun i j => D.e2 ((0 : ℂ) • Z) i j) = (1 : FlipCondition D.n ℂ) := EvalEvalCondition
  have addBound_2 := (hasDerivAtGt_4 Z).continuousAt.tendsto
  rw [submonoidInProof] at addBound_2
  have ev : φ =ᶠ[𝓝 0] Φ ∘ fun (ζ : ℂ) i j => D.e2 (ζ • Z) i j := (addBound_2.eventually (k _ univ_mem)).mono fun ζ hζ => by
    obtain ⟨y, -, b2Impl, b3Impl⟩ := hζ (ga ζ)
    rw [congrFun hφ ζ, trdegIdentity auImpl mvPolynomialEqSum (ga ζ) b2Impl]
    exact b3Impl
  rw [ev.deriv_eq, (analyticAtInProof_2.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ (hasDerivAtGt_4 Z) submonoidInProof.symm).deriv] at b
  exact (congrArg norm (fderivInProof_4 Z rfl)).symm.trans_le b

end PureShimura.Z.submonoidCondition
