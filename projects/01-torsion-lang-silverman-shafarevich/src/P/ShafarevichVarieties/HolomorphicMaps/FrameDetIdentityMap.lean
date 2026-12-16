import P.ShafarevichVarieties.HolomorphicMaps.ValuationSubringMatrixConditionData
import P.ShafarevichVarieties.SystemsOfHodgeBundles.AckBound
set_option autoImplicit false

open Filter Topology SmoothHypersurfaces SmoothHypersurfaces.Hodge
open Matrix hiding vec
open scoped InnerProductSpace

namespace ProjectiveVarieties.Hodge

theorem hMap_75.ackBound {N D a P k τ c : ℝ} (inlInr_2 : 0 < N) (D0Impl : 0 ≤ D) (h : D ≤ N⁻¹ * (a * P))
    (q : a ^ 2 ≤ N ^ 2 + τ ^ 2 * k + c * N ^ 2) : D ^ 2 * Real.exp (-(k / N ^ 2) * τ ^ 2 - c) ≤ P ^ 2 := by
  have h1 : D ^ 2 ≤ (N⁻¹ * (a * P)) ^ 2 := pow_le_pow_left₀ D0Impl h 2
  have h2 : a ^ 2 ≤ N ^ 2 * Real.exp (k / N ^ 2 * τ ^ 2 + c) := by
    refine q.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sq_nonneg N)))
    field_simp
    ring
  have e : -(k / N ^ 2) * τ ^ 2 - c = -(k / N ^ 2 * τ ^ 2 + c) := by ring
  rw [e, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  refine h1.trans ?_
  calc (N⁻¹ * (a * P)) ^ 2 = P ^ 2 / N ^ 2 * a ^ 2 := by field_simp
    _ ≤ P ^ 2 / N ^ 2 * (N ^ 2 * Real.exp (k / N ^ 2 * τ ^ 2 + c)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 inlInr_2.ne')]

theorem frameDetIdentityMap : NormedAddCommGroupInnerProduct_7 → MatrixAnalyticAtCondition → DetIdentityCondition_2 := by
  intro _ morSubalgebraEndGt B _ _ _ n r O θ 𝓗 h s m x hx ne w
  obtain ⟨C, A, Y, C0, -, hMap_4, du, -, ho⟩ := h.frame _ m
  have instValuationSubringMax : ∀ β : Fin r → ℂ, detIdentity β = ‖ev β‖ ^ 2 := fun β => (EuclideanSpace.norm_sq_eq (ev β)).symm
  have pos : 0 < ‖ev (x s)‖ := norm_pos_iff.2 fun e => ne (congrArg WithLp.ofLp e)
  have analyticAtGtPolynomial : AnalyticAt ℂ (fun t : ℂ => s + t • w) 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have e0 : s + (0 : ℂ) • w = s := by rw [zero_smul, add_zero]
  have nm : ∀ z : ℂ, ‖(Matrix.of fun _ _ : Fin 1 => ((‖ev (x s)‖⁻¹ : ℝ) : ℂ) * z).det‖ = ‖ev (x s)‖⁻¹ * ‖z‖ := fun z => by
    rw [det_fin_one, Matrix.of_apply, norm_mul, Complex.norm_real, norm_inv, norm_norm]
  refine morSubalgebraEndGt 1 (fun t => Matrix.of fun _ _ => ((‖ev (x s)‖⁻¹ : ℝ) : ℂ) * ⟪ev (Y (s + t • w) *ᵥ x s), ev (x (s + t • w))⟫_ℂ)
    _ 0 _ (C * ‖w‖ ^ 3) (fun a b => ?_) ?_ ?_ ?_
  · have ho' : ∀ᶠ t in 𝓝 (s + (0 : ℂ) • w), DifferentiableAt ℂ (fun t => (Y t)ᴴ *ᵥ x t) t := by
      rw [e0]
      exact ho x hx
    exact analyticAt_const.mul ((C2Impl.prodLeNorm analyticAtGtPolynomial ho' fun i => star (x s i)).congr (.of_forall fun t => (C2Impl.withLpEqStar _ _ _).symm))
  · show 0 < detIdentity (x (s + (0 : ℂ) • w))
    rw [e0, instValuationSubringMax]
    positivity
  · show _ = detIdentity (x (s + (0 : ℂ) • w))
    rw [nm, e0, hMap_4, one_mulVec, instValuationSubringMax, ← inner_self_re_eq_norm, inner_self_eq_norm_sq]
    field_simp
  · have algebraMapInProof_173 : ∀ᶠ t in 𝓝 (s + (0 : ℂ) • w), DetIdentityCondition (θ s (t - s)) (A t) (Y t) (C * ‖t - s‖ ^ 3) := by
      rw [e0]
      exact du
    filter_upwards [analyticAtGtPolynomial.continuousAt.eventually algebraMapInProof_173] with t d
    refine ⟨_, fun a b => (congrArg norm (sub_self _)).trans_le (norm_zero.trans_le (by positivity)), ?_⟩
    have q := d.2.2 (x s)
    have u : detIdentity (θ s (s + t • w - s) *ᵥ x s) = ‖t‖ ^ 2 * detIdentity (θ s w *ᵥ x s) := by
      rw [add_sub_cancel_left, map_smul, smul_mulVec, instValuationSubringMax, instValuationSubringMax, ← mul_pow, ← norm_smul]
      rfl
    rw [u, add_sub_cancel_left, norm_smul, instValuationSubringMax (x s), instValuationSubringMax (Y _ *ᵥ _), instValuationSubringMax (_ᴴ *ᵥ _)] at q
    rw [nm, instValuationSubringMax (x s), instValuationSubringMax (x (s + t • w)), sub_zero]
    refine hMap_75.ackBound pos (by positivity) (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)) ?_
    nlinarith [sq_nonneg ‖ev ((θ s (t • w))ᴴ *ᵥ x s)‖]

end ProjectiveVarieties.Hodge
