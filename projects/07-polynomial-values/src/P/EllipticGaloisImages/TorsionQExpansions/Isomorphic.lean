module
public import P.EllipticGaloisImages.TorsionQExpansions.PowerSeries2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Complex Real Filter Topology Function.Periodic
open scoped MatrixGroups Manifold

private lemma summableGtPowerSeries_4 {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ} (hp : 0 < p)
    (h : HasSumPowerSeriesCondition p A f φ) {t : ℂ} (ht : ‖t‖ < 1) :
    Summable fun n => ‖PowerSeries.coeff n φ‖ * ‖t‖ ^ n := by
  set c : ℝ := (‖t‖ + 1) / 2 with hc
  have ht0Impl : 0 ≤ ‖t‖ := norm_nonneg t
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c < 1 := by rw [hc]; linarith
  have htc : ‖t‖ < c := by rw [hc]; linarith
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  set y : ℝ := -(p : ℝ) * Real.log c / (2 * π) with hy
  have hy0 : 0 < y := by
    have differentiableOnEqExp := Real.log_neg hc0 hc1
    rw [hy]
    apply div_pos _ (by positivity)
    nlinarith
  let τ : ℍ := ⟨(y : ℂ) * Complex.I, by simpa using hy0⟩
  have hq : ‖qParam p (τ : ℂ)‖ = c := by
    rw [norm_qParam]
    have himImpl : im (τ : ℂ) = y := by simp [τ]
    rw [himImpl, hy]
    rw [show -2 * π * (-(p : ℝ) * Real.log c / (2 * π)) / p = Real.log c by
      field_simp]
    exact Real.exp_log hc0
  have hlim : Tendsto (fun n => ‖PowerSeries.coeff n φ‖ * c ^ n) atTop (𝓝 0) := by
    have h0 := tendsto_zero_iff_norm_tendsto_zero.mp (h τ).summable.tendsto_atTop_zero
    simpa only [norm_mul, norm_pow, hq] using h0
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (div_nonneg ht0Impl hc0.le) ((div_lt_one hc0).mpr htc)) ?_
  filter_upwards [hlim.eventually (gt_mem_nhds one_pos)] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ‖PowerSeries.coeff n φ‖ * ‖t‖ ^ n
      = (‖PowerSeries.coeff n φ‖ * c ^ n) * (‖t‖ / c) ^ n := by
        rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hc0.ne']
    _ ≤ 1 * (‖t‖ / c) ^ n := by gcongr
    _ = (‖t‖ / c) ^ n := one_mul _

private noncomputable def formalMultilinearSeries_2 (φ : PowerSeries ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun n => PowerSeries.coeff n φ

private lemma oneLeRadius {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ} (hp : 0 < p)
    (h : HasSumPowerSeriesCondition p A f φ) : 1 ≤ (formalMultilinearSeries_2 φ).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  refine (formalMultilinearSeries_2 φ).le_radius_of_summable_norm ?_
  have hr1 : ‖((r : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq]
    exact_mod_cast hr
  have hs := summableGtPowerSeries_4 hp h hr1
  rw [Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq] at hs
  simpa only [formalMultilinearSeries_2, FormalMultilinearSeries.ofScalars_norm] using hs

private lemma hasFPowerSeriesOnBallSum {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ}
    (hp : 0 < p) (h : HasSumPowerSeriesCondition p A f φ) :
    HasFPowerSeriesOnBall (formalMultilinearSeries_2 φ).sum (formalMultilinearSeries_2 φ) 0 1 :=
  ((formalMultilinearSeries_2 φ).hasFPowerSeriesOnBall
    (lt_of_lt_of_le zero_lt_one (oneLeRadius hp h))).mono zero_lt_one
    (oneLeRadius hp h)

private lemma sumEqQParam {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ}
    (h : HasSumPowerSeriesCondition p A f φ) (τ : ℍ) :
    (formalMultilinearSeries_2 φ).sum (qParam p (τ : ℂ)) = qParam p (τ : ℂ) ^ A * f τ := by
  have e : (formalMultilinearSeries_2 φ).sum (qParam p (τ : ℂ)) =
      ∑' n, PowerSeries.coeff n φ • qParam p (τ : ℂ) ^ n :=
    FormalMultilinearSeries.ofScalars_sum_eq _ _
  rw [e]
  simp only [smul_eq_mul]
  exact (h τ).tsum_eq

theorem HasSumPowerSeriesCondition.mDiff {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ} (hp : 0 < p)
    (h : HasSumPowerSeriesCondition p A f φ) : MDiff f := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hg := (hasFPowerSeriesOnBallSum hp h).differentiableOn
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hF : DifferentiableOn ℂ
      (fun z => (formalMultilinearSeries_2 φ).sum (qParam p z) / qParam p z ^ A) {z | 0 < z.im} := by
    intro z hz
    have hmem : qParam (p : ℝ) z ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
      exact norm_qParam_lt_one hp' hz
    have hgzImpl : DifferentiableAt ℂ (formalMultilinearSeries_2 φ).sum (qParam (p : ℝ) z) :=
      (hg _ hmem).differentiableAt (Metric.isOpen_eball.mem_nhds hmem)
    exact ((hgzImpl.comp z (hq z)).div ((hq z).pow A)
      (pow_ne_zero _ (qParam_ne_zero z))).differentiableWithinAt
  refine hF.congr fun z hz => ?_
  have hz' : 0 < z.im := hz
  have e := sumEqQParam h ⟨z, hz'⟩
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz']
  rw [eq_div_iff (pow_ne_zero _ (qParam_ne_zero _))]
  rw [mul_comm]
  exact e.symm

theorem HasSumPowerSeriesCondition.isomorphicImpl {p A : ℕ} {f : ℍ → ℂ} {φ ψ : PowerSeries ℂ} (hp : 0 < p)
    (hφ : HasSumPowerSeriesCondition p A f φ) (hψ : HasSumPowerSeriesCondition p A f ψ) : φ = ψ := by
  have h1 := hasFPowerSeriesOnBallSum hp hφ
  have h2 := hasFPowerSeriesOnBallSum hp hψ
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hagreeImpl : ∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 → (formalMultilinearSeries_2 φ).sum t = (formalMultilinearSeries_2 ψ).sum t := by
    intro t ht0Impl ht1Impl
    have himImpl : 0 < (invQParam (p : ℝ) t).im := by
      rw [im_invQParam]
      have differentiableOnEqExp : Real.log ‖t‖ < 0 := Real.log_neg (norm_pos_iff.mpr ht0Impl) ht1Impl
      have : -(p : ℝ) / (2 * π) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
      nlinarith
    have hq : qParam (p : ℝ) (invQParam (p : ℝ) t) = t := qParam_right_inv hp'.ne' ht0Impl
    have e1 := sumEqQParam hφ ⟨_, himImpl⟩
    have e2 := sumEqQParam hψ ⟨_, himImpl⟩
    simp only [hq] at e1 e2
    rw [e1, e2]
  have hconvInProof_2 : (formalMultilinearSeries_2 φ).sum =ᶠ[𝓝[≠] 0] (formalMultilinearSeries_2 ψ).sum := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with t ht ht1Impl
    exact hagreeImpl t ht (by simpa using ht1Impl)
  have h0 : (formalMultilinearSeries_2 φ).sum 0 = (formalMultilinearSeries_2 ψ).sum 0 :=
    tendsto_nhds_unique
      ((h1.hasFPowerSeriesAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hconvInProof_2)
      (h2.hasFPowerSeriesAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have logHeightLeFinrank := eventuallyEq_nhds_of_eventuallyEq_nhdsNE hconvInProof_2 h0
  have hHasFPowerSeriesAt : formalMultilinearSeries_2 φ = formalMultilinearSeries_2 ψ :=
    (h1.hasFPowerSeriesAt.congr logHeightLeFinrank).eq_formalMultilinearSeries h2.hasFPowerSeriesAt
  have hc := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ hHasFPowerSeriesAt
  ext n
  exact congr_fun hc n

end Corollaries
