import Mathlib
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.InfDistIsBounded
set_option autoImplicit false

noncomputable section
namespace PureShimura.InvariantKernel
open Matrix Complex
open Metric Filter Topology

theorem isOpenIsOpenLt_2 : DifferentiableOnTendstoCondition := by
  intro F s p M hs hp hF hper hM hlim
  classical
  have hUo : IsOpen {z : ℂ | -2 * s < z.im} := isOpen_lt continuous_const Complex.continuous_im
  set G : ℂ → ℂ := fun z => if -2 * s < z.im then F z else 0 with hGdef
  have hPeriodicEqBy : Function.Periodic G (p : ℂ) := by
    intro z
    simp only [hGdef, Complex.add_im, Complex.ofReal_im, add_zero]
    split_ifs with h
    · exact hper z h
    · rfl
  have errInProof_15 : ∀ z : ℂ, -2 * s < z.im → G =ᶠ[𝓝 z] F := by
    intro z hz
    filter_upwards [hUo.mem_nhds hz] with w hw
    simp only [hGdef, if_pos (show -2 * s < w.im from hw)]
  have differentiableAtInProof_33 : ∀ z : ℂ, -2 * s < z.im → DifferentiableAt ℂ G z := by
    intro z hz
    exact (hF.differentiableAt (hUo.mem_nhds hz)).congr_of_eventuallyEq (errInProof_15 z hz)
  have logHeightLeFinrank : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
    Filter.tendsto_comap.eventually (eventually_gt_atTop 0)
  have hTendstoEqBy_5 : Tendsto G (comap Complex.im atTop) (𝓝 0) := by
    refine Tendsto.congr' ?_ hlim
    filter_upwards [logHeightLeFinrank] with z hz
    simp only [hGdef, if_pos (show -2 * s < z.im by linarith)]
  have t2SpaceInProof_4 : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ G z := by
    filter_upwards [logHeightLeFinrank] with z hz
    exact differentiableAtInProof_33 z (by linarith)
  set Φ := Function.Periodic.cuspFunction p G with hΦ
  have hPeriodicIdentity_4 : Φ 0 = 0 := Function.Periodic.cuspFunction_zero_of_zero_at_inf hp hTendstoEqBy_5
  have hDifferentiableAtIdentity_26 : DifferentiableAt ℂ Φ 0 :=
    Function.Periodic.differentiableAt_cuspFunction_zero hp hPeriodicEqBy t2SpaceInProof_4
      (Filter.ZeroAtFilter.boundedAtFilter hTendstoEqBy_5)
  have hpi : 0 < Real.pi := Real.pi_pos
  set R₀ := Real.exp (4 * Real.pi * s / p) with hR₀
  set R₁ := Real.exp (2 * Real.pi * s / p) with hR₁
  have hExpPosIdentity_6 : 0 < R₁ := Real.exp_pos _
  have hOneLtExpIffIdentity : 1 < R₁ := Real.one_lt_exp_iff.mpr (by positivity)
  have hByIdentity_793 : R₁ < R₀ := by
    rw [hR₁, hR₀, Real.exp_lt_exp]
    apply div_lt_div_of_pos_right _ hp
    nlinarith
  have hDifferentiableAtEqBy : ∀ q ∈ ball (0 : ℂ) R₀, DifferentiableAt ℂ Φ q := by
    intro q hq
    by_cases hq0Impl : q = 0
    · subst hq0Impl; exact hDifferentiableAtIdentity_26
    rw [← Function.Periodic.qParam_right_inv hp.ne' hq0Impl]
    apply Function.Periodic.differentiableAt_cuspFunction hp.ne' hPeriodicEqBy
    apply differentiableAtInProof_33
    rw [Function.Periodic.im_invQParam]
    have hqnImpl : 0 < ‖q‖ := norm_pos_iff.mpr hq0Impl
    have hMulLeM : ‖q‖ < R₀ := by simpa using hq
    have hL : Real.log ‖q‖ < 4 * Real.pi * s / p := by
      rw [Real.log_lt_iff_lt_exp hqnImpl]; exact hMulLeM
    have hL' : Real.log ‖q‖ * p < 4 * Real.pi * s := (lt_div_iff₀ hp).mp hL
    have : -p / (2 * Real.pi) * Real.log ‖q‖ = -(Real.log ‖q‖ * p) / (2 * Real.pi) := by ring
    rw [this, lt_div_iff₀ (by positivity)]
    nlinarith
  set g := dslope Φ 0 with hg
  have hgd : DifferentiableOn ℂ g (ball (0 : ℂ) R₀) :=
    (differentiableOn_dslope (ball_mem_nhds 0 (by linarith))).2
      (fun q hq => (hDifferentiableAtEqBy q hq).differentiableWithinAt)
  have hSphereMembership_2 : ∀ q ∈ sphere (0 : ℂ) R₁, ‖g q‖ ≤ M / R₁ := by
    intro q hq
    have hqnImpl : ‖q‖ = R₁ := by simpa using hq
    have hq0Impl : q ≠ 0 := by
      intro h; rw [h, norm_zero] at hqnImpl; linarith
    rw [hg, dslope_of_ne _ hq0Impl, slope_def_field, hPeriodicIdentity_4, sub_zero, sub_zero, norm_div, hqnImpl]
    apply div_le_div_of_nonneg_right _ hExpPosIdentity_6.le
    rw [hΦ, Function.Periodic.cuspFunction_eq_of_nonzero _ _ hq0Impl]
    have himImpl : (Function.Periodic.invQParam p q).im = -s := by
      rw [Function.Periodic.im_invQParam, hqnImpl, hR₁, Real.log_exp]
      field_simp
    simp only [hGdef, if_pos (show -2 * s < (Function.Periodic.invQParam p q).im by rw [himImpl]; linarith)]
    exact hM _ himImpl
  have hmax : ‖g 1‖ ≤ M / R₁ := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ hExpPosIdentity_6.ne']
      exact hgd.mono (closedBall_subset_ball hByIdentity_793)
    · intro z hz
      rw [frontier_ball _ hExpPosIdentity_6.ne'] at hz
      exact hSphereMembership_2 z hz
    · rw [closure_ball _ hExpPosIdentity_6.ne']
      simp [hOneLtExpIffIdentity.le]
  have hg1 : g 1 = F 0 := by
    rw [hg, dslope_of_ne _ one_ne_zero, slope_def_field, hPeriodicIdentity_4, sub_zero, sub_zero, div_one]
    have h1 : Function.Periodic.qParam p 0 = 1 := by simp [Function.Periodic.qParam]
    rw [← h1, hΦ, Function.Periodic.eq_cuspFunction hp.ne' hPeriodicEqBy 0]
    simp only [hGdef, Complex.zero_im]
    rw [if_pos (by linarith)]
  rw [← hg1]
  calc ‖g 1‖ ≤ M / R₁ := hmax
    _ = M * Real.exp (-(2 * Real.pi * s / p)) := by rw [Real.exp_neg, div_eq_mul_inv]

end PureShimura.InvariantKernel
