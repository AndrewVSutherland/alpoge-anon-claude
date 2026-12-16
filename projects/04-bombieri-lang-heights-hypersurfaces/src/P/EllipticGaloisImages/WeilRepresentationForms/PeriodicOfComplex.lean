module
public import P.EllipticGaloisImages.WeilRepresentationForms.DerivEval

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real Filter Topology
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma pStrictBound_3 : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos

private lemma hasSumGtUpperHalfPlane {f : ℍ → ℂ} {g : ℕ → ℂ} {y₀ : ℝ}
    (hg : ∀ τ : ℍ, y₀ < τ.im → HasSum (fun m => g m * Function.Periodic.qParam p τ ^ m) (f τ))
    {q : ℂ} (hq0Impl : q ≠ 0) (hq1Impl : ‖q‖ < 1) (hqyImpl : ‖q‖ < Real.exp (-2 * π * y₀ / p)) :
    HasSum (fun m => g m * q ^ m) (UpperHalfPlane.cuspFunction p f q) := by
  have hp : (0 : ℝ) < p := pStrictBound_3
  have h1 := Function.Periodic.im_invQParam_pos_of_norm_lt_one hp hq1Impl hq0Impl
  let τ : ℍ := ⟨Function.Periodic.invQParam p q, h1⟩
  have hτ : y₀ < τ.im := by
    change y₀ < (Function.Periodic.invQParam p q).im
    rw [Function.Periodic.im_invQParam]
    have differentiableOnEqExp : Real.log ‖q‖ < -2 * π * y₀ / p := by
      rw [Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hq0Impl)]
      exact hqyImpl
    have hc : 0 < (p : ℝ) / (2 * π) := by positivity
    have key : y₀ = -((p : ℝ) / (2 * π)) * (-2 * π * y₀ / p) := by
      field_simp
    rw [key, neg_div]
    exact mul_lt_mul_of_neg_left differentiableOnEqExp (neg_neg_of_pos hc)
  have hF : UpperHalfPlane.cuspFunction p f q = f τ := by
    simpa [UpperHalfPlane.cuspFunction, UpperHalfPlane.ofComplex_apply_of_im_pos h1] using
      Function.Periodic.cuspFunction_eq_of_nonzero (p : ℝ) (f ∘ ofComplex) hq0Impl
  rw [hF]
  have hAevalEqMapSub : Function.Periodic.qParam p (τ : ℂ) = q :=
    Function.Periodic.qParam_right_inv hp.ne' hq0Impl
  simpa [hAevalEqMapSub] using hg τ hτ

private noncomputable def nNReal_3 (p : ℕ) (y₀ : ℝ) : NNReal :=
  ⟨min 1 (Real.exp (-2 * π * y₀ / p)), le_min zero_le_one (Real.exp_pos _).le⟩

private lemma hasFPowerSeriesOnBallUpdate {f : ℍ → ℂ} {g : ℕ → ℂ} {y₀ : ℝ}
    (hg : ∀ τ : ℍ, y₀ < τ.im → HasSum (fun m => g m * Function.Periodic.qParam p τ ^ m) (f τ)) :
    HasFPowerSeriesOnBall (Function.update (UpperHalfPlane.cuspFunction p f) 0 (g 0))
      (.ofScalars ℂ g) 0 (nNReal_3 p y₀) := by
  have hr : ∀ {q : ℂ}, ‖q‖ < (nNReal_3 p y₀ : ℝ) →
      ‖q‖ < 1 ∧ ‖q‖ < Real.exp (-2 * π * y₀ / p) := by
    intro q hq
    exact lt_min_iff.mp hq
  constructor
  · refine le_of_forall_lt_imp_le_of_dense fun r hr' ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · lift r to NNReal using (hr'.trans ENNReal.coe_lt_top).ne
      have hrltImpl : (r : ℝ) < (nNReal_3 p y₀ : ℝ) := by exact_mod_cast hr'
      have hnorm : ‖((r : ℝ) : ℂ)‖ < (nNReal_3 p y₀ : ℝ) := by
        simpa using hrltImpl
      apply FormalMultilinearSeries.le_radius_of_summable
      simpa [norm_mul, mul_comm, mul_left_comm, mul_assoc] using
        (hasSumGtUpperHalfPlane hg (q := ((r : ℝ) : ℂ)) (by exact_mod_cast hr0)
          (hr hnorm).1 (hr hnorm).2).summable.norm
  · exact ENNReal.coe_pos.mpr (by
      change (0 : ℝ) < min 1 (Real.exp (-2 * π * y₀ / p))
      exact lt_min zero_lt_one (Real.exp_pos _))
  · intro y hy
    rw [Metric.eball_coe, mem_ball_zero_iff] at hy
    rcases eq_or_ne y 0 with rfl | hy'
    · simpa +contextual [zero_pow_eq] using hasSum_ite_eq 0 (g 0)
    · simpa [Function.update_of_ne hy', mul_comm] using
        hasSumGtUpperHalfPlane hg hy' (hr hy).1 (hr hy).2

open scoped Manifold in
theorem periodicOfComplex {f : ℍ → ℂ} (hf : MDiff f)
    (hper : ∀ τ : ℍ, f ((p : ℝ) +ᵥ τ) = f τ) {g : ℕ → ℂ} {y₀ : ℝ}
    (hg : ∀ τ : ℍ, y₀ < τ.im → HasSum (fun m => g m * Function.Periodic.qParam p τ ^ m) (f τ)) :
    MDiffHasSumCondition p 0 f g := by
  have hp : (0 : ℝ) < p := pStrictBound_3
  have hPeriodicIdentity_5 : Function.Periodic (f ∘ ofComplex) (p : ℝ) :=
    UpperHalfPlane.periodic_comp_ofComplex hper
  have H1 := hasFPowerSeriesOnBallUpdate hg
  have hfeq : f = fun τ : ℍ =>
      Function.update (UpperHalfPlane.cuspFunction p f) 0 (g 0) (Function.Periodic.qParam p τ) := by
    funext τ
    rw [Function.update_of_ne (Function.Periodic.qParam_ne_zero _),
      UpperHalfPlane.eq_cuspFunction τ hp.ne' hPeriodicIdentity_5]
  have hbdd : IsBoundedAtImInfty f := by
    have ht : Tendsto f atImInfty (𝓝 (g 0)) := by
      rw [hfeq]
      simpa [Function.update_self, Function.comp_def] using
        H1.hasFPowerSeriesAt.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hp)
    exact ht.isBigO_one ℝ
  have hfaImpl : AnalyticAt ℂ (UpperHalfPlane.cuspFunction p f) 0 :=
    analyticAt_cuspFunction_zero hp hPeriodicIdentity_5 hf hbdd
  have H2 : g 0 = UpperHalfPlane.cuspFunction p f 0 := by
    have L1 := H1.hasFPowerSeriesAt.continuousAt
    have L2 := hfaImpl.continuousAt
    have := (L1.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE L2).mp <|
      by filter_upwards [self_mem_nhdsWithin] with a ha using Function.update_of_ne ha ..
    simpa [Function.update_self] using this.eq_of_nhds
  rw [Function.update_eq_self_iff.mpr H2] at H1
  have hcoeff : ∀ m, (qExpansion p f).coeff m = g m := by
    intro m
    have := congr_arg (FormalMultilinearSeries.coeff · m)
      (H1.hasFPowerSeriesAt.eq_formalMultilinearSeries hfaImpl.hasFPowerSeriesAt)
    simp only [FormalMultilinearSeries.coeff_ofScalars] at this
    rw [this, qExpansion_coeff, div_eq_mul_inv, mul_comm]
  refine ⟨hf, fun τ => ?_⟩
  simpa [hcoeff, smul_eq_mul] using hasSum_qExpansion hp hPeriodicIdentity_5 hf hbdd τ

end Corollaries
