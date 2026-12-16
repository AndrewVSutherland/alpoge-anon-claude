import P.ShafarevichVarieties.SystemsOfHodgeBundles.GeneralPosition
import P.ShafarevichVarieties.SystemsOfHodgeBundles.AckBound
set_option autoImplicit false

open Filter Topology SmoothHypersurfaces SmoothHypersurfaces.Hodge
open Matrix hiding vec
open scoped InnerProductSpace

namespace ProjectiveVarieties.Hodge
theorem sizedInProof_4 : NormedAddCommGroupInnerProduct_7 → MatrixAnalyticAtCondition → AnalyticAtMatrixGramCondition_2 := by
  intro gp morSubalgebraEndGt B _ _ _ n r O θ 𝓗 h p Φ t₀ x analyticAtGtPolynomial m hx pos
  obtain ⟨C, A, Y, C0, -, hMap_4, du, -, ho⟩ := h.frame _ m
  obtain ⟨y, killingFormEqZero, sp, e⟩ := (gp _ p fun a => ev (x a (Φ t₀))).2.2.2.2.2 pos
  obtain ⟨K, K0, hK⟩ := analyticAtGtPolynomial.differentiableAt.isBigO_sub.exists_nonneg
  have instValuationSubringMax : ∀ β : Fin r → ℂ, detIdentity β = ‖ev β‖ ^ 2 := fun β => (EuclideanSpace.norm_sq_eq (ev β)).symm
  refine morSubalgebraEndGt p (fun t => Matrix.of fun a b => ⟪ev (Y (Φ t) *ᵥ (y a).ofLp), ev (x b (Φ t))⟫_ℂ) _ t₀ 0 (p * (C * K ^ 3)) (fun a b => ?_) pos ?_ ?_
  · exact (C2Impl.prodLeNorm analyticAtGtPolynomial (ho _ (hx b).1) fun i => star ((y a).ofLp i)).congr (.of_forall fun t => (C2Impl.withLpEqStar _ _ _).symm)
  · refine Eq.trans (congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => ‖M.det‖ ^ 2) (Matrix.ext fun a b => ?_)) e
    exact congrArg (fun u => ⟪ev u, ev (x b (Φ t₀))⟫_ℂ) ((congrArg (· *ᵥ (y a).ofLp) hMap_4).trans (one_mulVec _))
  · filter_upwards [analyticAtGtPolynomial.continuousAt.eventually du, hK.bound] with t d l
    have g := gp _ p fun a => ev (x a (Φ t))
    refine ⟨_, fun a b => (congrArg norm (sub_self _)).trans_le (norm_zero.trans_le (by positivity)),
      C2Impl.ackBound g.2.1 C0 (norm_nonneg _) l (g.2.2.2.2.1 fun a => ev (Y (Φ t) *ᵥ (y a).ofLp)) fun a => ?_⟩
    have q := d.2.2 (y a).ofLp
    have u : ‖ev (y a).ofLp‖ = 1 := killingFormEqZero.1 a
    have z : ‖ev (0 : Fin r → ℂ)‖ = 0 := norm_zero
    rw [C2Impl.isKillingDistinct (fun b => (hx b).2 _) (sp.le (Submodule.subset_span ⟨a, rfl⟩)), instValuationSubringMax, instValuationSubringMax, instValuationSubringMax, instValuationSubringMax, u, z] at q
    nlinarith [sq_nonneg ‖ev ((θ (Φ t₀) (Φ t - Φ t₀))ᴴ *ᵥ (y a).ofLp)‖]
end ProjectiveVarieties.Hodge
