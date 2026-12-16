import P.PureShimuraVarieties.DerivativeEstimates.ArithmeticActionIdentity
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn
import P.PureShimuraVarieties.DerivativeEstimates.LamNeZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.InvariantKernel.onePoint_31
open Matrix Filter Topology PureShimura.AutomorphicForms.P
open PureShimura.AutomorphicForms (adjoinEqA BasisAevalIdentityCondition idealInProof cardEqT)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
variable {D : Dt} {u u' g : MatrixMvPolynomialCondition D.n ℝ → ℂ} {k : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} {γ δ : memPts D.n}

theorem analyticOnNhdBall_2 (c : MatrixIsOpenConvexIsConnectedData D) (h : D.OpensDifferentiableAtToMulData u) : AnalyticOnNhd ℂ (fun v => u (c.pt v)) c.Ω := fun v hvImpl =>
  AutomorphicForms.Y.analyticAtGt h ((c.op.1.eventually_mem hvImpl).mono fun w m => (c.bij.1 w m).1)
    ((MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.natDegreeNeEval c.B.mulVecLin v).congr ((c.op.1.eventually_mem hvImpl).mono fun w m => (MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.submatrixEqMatrix c m).symm))
theorem vanishingIdealEqIdeal_2 (c : MatrixIsOpenConvexIsConnectedData D) (h : D.OpensDifferentiableAtToMulData u) (h' : D.OpensDifferentiableAtToMulData u') (hg : D.OpensDifferentiableAtToMulData g) (e : ∀ y ∈ D.X, u y * g y = u' y * g y)
    (n : ∃ y ∈ D.X, g y ≠ 0) : ∀ y ∈ D.X, u y = u' y := fun y hy => by
  obtain ⟨x, hx, n⟩ := n
  obtain ⟨m, p, -⟩ := c.bij.2 x hx
  have := (analyticOnNhdBall_2 c h).eqOn_of_preconnected_of_eventuallyEq (analyticOnNhdBall_2 c h') c.op.2.1.isPreconnected m
    ((((analyticOnNhdBall_2 c hg _ m).continuousAt.eventually_ne (by rwa [p])).and (c.op.1.eventually_mem m)).mono fun w a =>
      mul_right_cancel₀ a.1 (e _ (c.bij.1 w a.2).1)) (c.bij.2 y hy).1
  simpa only [(c.bij.2 y hy).2.1] using this
variable (cn : BasisAevalIdentityCondition)
include cn
theorem idealInProof_27 (c : MatrixIsOpenConvexIsConnectedData D) (a : ArithmeticActionCondition_2 D.L D.y₀ γ) (h : D.OpensDifferentiableAtToMulData u) : D.OpensDifferentiableAtToMulData (idealInProof D γ k u) :=
  powGt (f := fun y => u (arithmeticAction γ y)) ((pullIff c).2 ((((pullIff c).1 h).comp (c.differentiableAtGtTop γ a).differentiableOn fun v m =>
    (c.bij.2 _ (arithmeticActionMembership a (c.bij.1 v m).1)).1).congr fun v m => congrArg u (c.bij.2 _ (arithmeticActionMembership a (c.bij.1 v m).1)).2.1.symm))
      (castGtMembership cn _).1 (fun _ hy => (valuationSubringValuation cn a hy).1) k
theorem updateEqArithmeticAction (a : ArithmeticActionCondition_2 D.L D.y₀ γ) (hy : y ∈ D.X) : idealInProof D δ k u (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k * idealInProof D (δ * γ) k u y := by
  rw [idealInProof, idealInProof, arithmeticActionIdentity, mulIdentity_14, (valuationSubringValuation cn a hy).2.1, mul_pow, ← div_div, mul_div_cancel₀ _ (pow_ne_zero _ (valuationSubringValuation cn a hy).1)]
theorem isSl2TripleInProof (a : ArithmeticActionCondition_2 D.L D.y₀ γ) (b : ArithmeticActionCondition_2 D.L D.y₀ δ) (l : ∀ y ∈ D.X, u (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k * u y) (hy : y ∈ D.X) :
    idealInProof D (γ * δ) k u y = idealInProof D δ k u y := by
  rw [idealInProof, idealInProof, arithmeticActionIdentity, mulIdentity_14, (valuationSubringValuation cn b hy).2.1, mul_pow, l _ (arithmeticActionMembership b hy),
    mul_div_mul_left _ _ (pow_ne_zero _ (valuationSubringValuation cn a (arithmeticActionMembership b hy)).1)]
theorem idealIffArithmeticAction (a : ArithmeticActionCondition_2 D.L D.y₀ γ) (hy : y ∈ D.X) : idealInProof D γ k u y = u y ↔ u (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k * u y := by
  rw [idealInProof, div_eq_iff (pow_ne_zero _ (valuationSubringValuation cn a hy).1), mul_comm]
theorem oneLeCastGt : ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ γ, ArithmeticActionCondition_2 D.L D.y₀ γ → ∀ y ∈ D.X, 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.castGt (adjoinEqA D γ) y‖ := by
  obtain ⟨C, c, h, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (h _ mvPolynomialEqSum).2.2.2.2
  refine ⟨C, c, C0, fun γ a y hy => ?_⟩
  obtain ⟨-, x2Impl, -, powBoundInProof_2, -⟩ := h y hy
  have powerSeries : 0 ≤ C * (1 + ‖y‖) ^ c := by positivity
  have T1 := powBoundInProof_2.trans (mul_le_of_le_one_right powerSeries x2Impl)
  rw [← (valuationSubringValuation cn a hy).2.2] at powBoundInProof_2
  have powBoundInProof_8 := powBoundInProof_2.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) (h _ (arithmeticActionMembership a hy)).2.1) powerSeries)
  refine (one_le_sq_iff₀ (by positivity)).1 (powBoundInProof_8.trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ T1 two_ne_zero) (sq_nonneg _)

end PureShimura.InvariantKernel.onePoint_31
