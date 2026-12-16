import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.SetTrdeg
import P.EllipticTranscendence.PeriodLattices.Hyp

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open UpperHalfPlane hiding I
open Real Complex Filter Topology ModularForm
open scoped MatrixGroups ModularForm Manifold

namespace UnlikelyIntersections.Z.E2SlashActionHasDerivAtDenomZpowTheory

noncomputable section

theorem hasDerivAtPeriodic_3 (z : ℂ) :
    HasDerivAt (Function.Periodic.qParam 1) (2 * π * I * Function.Periodic.qParam 1 z) z := by
  have h2 : HasDerivAt (fun w : ℂ => cexp (2 * π * I * w / ((1 : ℝ) : ℂ)))
      (cexp (2 * π * I * z / ((1 : ℝ) : ℂ)) * (2 * π * I * 1 / ((1 : ℝ) : ℂ))) z :=
    (((hasDerivAt_id z).const_mul (2 * π * I)).div_const _).cexp
  refine h2.congr_deriv ?_
  simp only [Function.Periodic.qParam, ofReal_one, div_one, mul_one]
  ring

theorem mulNeZero_10 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]

theorem derivativeEqDeriv {f : ℍ → ℂ} (hper : Function.Periodic (f ∘ ofComplex) ((1 : ℝ) : ℂ))
    (hdiff : ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (cuspFunction 1 f) q) (τ : ℍ) :
    Derivative.normalizedDerivOfComplex f τ =
      deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 τ) * Function.Periodic.qParam 1 τ := by
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have heq : (f ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)] (cuspFunction 1 f ∘ Function.Periodic.qParam 1) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    have hw' : ((ofComplex w : ℍ) : ℂ) = w := by rw [ofComplex_apply_of_im_pos hw]
    have h1 := eq_cuspFunction (f := f) (ofComplex w) one_ne_zero hper
    rw [hw'] at h1
    exact h1.symm
  have hd := ((hdiff _ hq).hasDerivAt.comp (τ : ℂ) (hasDerivAtPeriodic_3 τ)).congr_of_eventuallyEq heq
  rw [Derivative.normalizedDerivOfComplex, hd.deriv]
  rw [show (2 * π * I)⁻¹ * (deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 τ) *
      (2 * π * I * Function.Periodic.qParam 1 τ)) = deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 τ) *
      Function.Periodic.qParam 1 τ * ((2 * π * I)⁻¹ * (2 * π * I)) by ring,
    inv_mul_cancel₀ mulNeZero_10, mul_one]

theorem analyticAtCuspFunction_5 {f : ℍ → ℂ}
    (hdiff : ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (cuspFunction 1 f) q) :
    AnalyticAt ℂ (cuspFunction 1 f) 0 :=
  DifferentiableOn.analyticAt
    (fun q hq => (hdiff q (mem_ball_zero_iff.mp hq)).differentiableWithinAt)
    (Metric.ball_mem_nhds (0 : ℂ) one_pos)

theorem tendstoDerivative {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ ofComplex) ((1 : ℝ) : ℂ))
    (hdiff : ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (cuspFunction 1 f) q) :
    Tendsto (Derivative.normalizedDerivOfComplex f) atImInfty (𝓝 0) := by
  have hc : ContinuousAt (deriv (cuspFunction 1 f)) 0 :=
    (analyticAtCuspFunction_5 hdiff).deriv.continuousAt
  have hq := qParam_tendsto_atImInfty (h := 1) one_pos
  have h3 := (hc.tendsto.comp hq).mul hq
  rw [mul_zero] at h3
  exact h3.congr (fun τ => (derivativeEqDeriv hper hdiff τ).symm)

theorem tendstoAtImInfty_9 {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ ofComplex) ((1 : ℝ) : ℂ))
    (hdiff : ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (cuspFunction 1 f) q) :
    Tendsto f atImInfty (𝓝 (cuspFunction 1 f 0)) :=
  ((analyticAtCuspFunction_5 hdiff).continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr
    (fun τ => eq_cuspFunction τ one_ne_zero hper)

theorem periodicEisensteinSeries : Function.Periodic (EisensteinSeries.E2 ∘ ofComplex) ((1 : ℝ) : ℂ) := by
  intro w
  rw [ofReal_one]
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + 1).im := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw1, ofComplex_apply_of_im_pos hw]
    rw [EisensteinSeries.E2_eq_tsum_cexp, EisensteinSeries.E2_eq_tsum_cexp]
    have h : cexp (2 * π * I * ((⟨w + 1, hw1⟩ : ℍ) : ℂ)) = cexp (2 * π * I * ((⟨w, hw⟩ : ℍ) : ℂ)) := by
      change cexp (2 * π * I * (w + 1)) = cexp (2 * π * I * w)
      rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [h]
  · have hw1 : (w + 1).im ≤ 0 := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos hw1,
      ofComplex_apply_of_im_nonpos (not_lt.mp hw)]

theorem differentiableAtCuspFunction (q : ℂ) (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ (cuspFunction 1 EisensteinSeries.E2) q :=
  differentiableAt_cuspFunction one_pos periodicEisensteinSeries E2_mdifferentiable
    EisensteinSeries.isBoundedAtImInfty_E2 hq

theorem cuspFunctionEqOne : cuspFunction 1 EisensteinSeries.E2 0 = 1 := by
  have hs : ∀ τ : ℍ, HasSum (fun m : ℕ => (if m = 0 then (1 : ℂ) else
      -24 * (ArithmeticFunction.sigma 1 m : ℂ)) • Function.Periodic.qParam 1 (τ : ℂ) ^ m)
      (EisensteinSeries.E2 τ) := fun τ => by
    simpa only [Function.Periodic.qParam, ofReal_one, div_one] using
      EisensteinSeries.hasSum_qExpansion_E2 τ
  have h := (hasFPowerSeriesOnBall_cuspFunction one_pos (analyticAtCuspFunction_5 differentiableAtCuspFunction) hs).coeff_zero
    (fun _ => 0)
  rw [← h]
  simp

theorem periodicOfComplex_2 {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    Function.Periodic ((f : ℍ → ℂ) ∘ ofComplex) ((1 : ℝ) : ℂ) :=
  SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL

theorem differentiableAtCuspFunction_2 {k : ℤ} (f : ModularForm 𝒮ℒ k) (q : ℂ) (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ (cuspFunction 1 f) q :=
  ModularFormClass.differentiableAt_cuspFunction f one_pos one_mem_strictPeriods_SL hq

theorem cuspFunctionEqOne_2 {k : ℕ} (hk : 3 ≤ k) (hk2Impl : Even k) : cuspFunction 1 (E hk) 0 = 1 := by
  rw [UpperHalfPlane.cuspFunction_apply_zero one_pos (analyticAtCuspFunction_5 (differentiableAtCuspFunction_2 _)) (periodicOfComplex_2 _),
    ← UpperHalfPlane.qExpansion_coeff_zero one_pos (analyticAtCuspFunction_5 (differentiableAtCuspFunction_2 _)) (periodicOfComplex_2 _)]
  exact EisensteinSeries.E_qExpansion_coeff_zero hk hk2Impl

theorem gEqZero_15 {k : ℤ} (hk : k < 12) (g : ℍ → ℂ)
    (hinv : ∀ γ : SL(2, ℤ), g ∣[k] γ = g) (hg : MDiff g) (hlim : Tendsto g atImInfty (𝓝 0)) :
    g = 0 := by
  let f : ModularForm 𝒮ℒ k :=
    { toFun := g
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ hinv γ
      holo' := hg
      bdd_at_cusps' := fun {c} hc => by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hinv γ]
        exact hlim.isBigO_one ℝ }
  have hper := periodicOfComplex_2 f
  have han := analyticAtCuspFunction_5 (differentiableAtCuspFunction_2 f)
  have h0 : (qExpansion 1 f).coeff 0 = 0 := by
    rw [UpperHalfPlane.qExpansion_coeff_zero one_pos han hper]
    exact IsZeroAtImInfty.valueAtInfty_eq_zero hlim
  have hc : ModularForm.toCuspForm f h0 = 0 :=
    rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve hk) _
  funext z
  have h1 := congrArg (fun F : CuspForm 𝒮ℒ k => F z) hc
  have h2 : f z = 0 := by simpa using h1
  exact h2

theorem powIdentity_9 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring


theorem hasDerivAtEisensteinSeries (γ : SL(2, ℤ)) (z : ℍ) :
    HasDerivAt (EisensteinSeries.D2 γ ∘ ofComplex)
      (2 * π * I * (γ 1 0 : ℂ) * (-((γ 1 0 : ℂ) * ((denom γ z) ^ 2)⁻¹))) z := by
  have h := hasDerivAt_denom_zpow (γ : GL (Fin 2) ℝ) (-1) z
  simp at h
  have h' := h.const_mul (2 * π * I * (γ 1 0 : ℂ))
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  simp only [Function.comp_apply, EisensteinSeries.D2, ofComplex_apply_of_im_pos hw]
  rw [div_eq_mul_inv]

theorem modularFormSLSlashEq {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) : (⇑f : ℍ → ℂ) ∣[k] γ = ⇑f := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn f _ ⟨γ, rfl⟩

theorem denomIdentity_5 {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) (z : ℍ) :
    f (γ • z) * denom γ z ^ (-k) = f z := by
  have h := congrFun (modularFormSLSlashEq f γ) z
  rwa [SL_slash_apply] at h

def cartanMatrixIdentity : ℍ → ℂ := fun τ =>
  Derivative.normalizedDerivOfComplex EisensteinSeries.E2 τ - (EisensteinSeries.E2 τ ^ 2 - E₄ τ) / 12

def univIdentity_2 : ℍ → ℂ := fun τ =>
  Derivative.normalizedDerivOfComplex (⇑E₄) τ - 4 * 12⁻¹ * EisensteinSeries.E2 τ * E₄ τ + E₆ τ / 3

def continuousLinearMapInProof : ℍ → ℂ := fun τ =>
  Derivative.normalizedDerivOfComplex (⇑E₆) τ - 6 * 12⁻¹ * EisensteinSeries.E2 τ * E₆ τ + E₄ τ ^ 2 / 2

theorem detIdentity_6 {d c e2 detIdentity_106 e4 A B logHeightDistinct : ℂ} (hd : d ≠ 0)
    (h1 : B * (d ^ 2)⁻¹ = e2 - 1 / (2 * (π ^ 2 / 6)) * (2 * π * I * c / d))
    (h2 : detIdentity_106 - 1 / (2 * (π ^ 2 / 6)) * ((2 * π * I)⁻¹ * (2 * π * I * c * -(c * (d ^ 2)⁻¹))) =
      A * (d ^ 4)⁻¹ - 2 * (2 * π * I)⁻¹ * (c / d) * (e2 - 1 / (2 * (π ^ 2 / 6)) * (2 * π * I * c / d)))
    (h3 : logHeightDistinct * (d ^ 4)⁻¹ = e4) :
    (A - (B ^ 2 - logHeightDistinct) / 12) * (d ^ 4)⁻¹ = detIdentity_106 - (e2 ^ 2 - e4) / 12 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (A - (B ^ 2 - logHeightDistinct) / 12) * (d ^ 4)⁻¹ = A * (d ^ 4)⁻¹ - (B * (d ^ 2)⁻¹) ^ 2 / 12
    + logHeightDistinct * (d ^ 4)⁻¹ / 12 by ring, h1, sub_eq_iff_eq_add.mp h2.symm, h3]
  field_simp
  ring_nf
  simp only [I_sq, powIdentity_9]
  ring

theorem sLSlashApplyDenomEq (γ : SL(2, ℤ)) : cartanMatrixIdentity ∣[(4 : ℤ)] γ = cartanMatrixIdentity := by
  funext z
  rw [SL_slash_apply]
  have hd0Impl : denom γ z ≠ 0 := denom_ne_zero _ _
  have h1 := congrFun (EisensteinSeries.E2_slash_action γ) z
  rw [SL_slash_apply] at h1
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2] at h1
  have h2 := congrFun (Derivative.normalizedDerivOfComplex_SL_slash (k := 2) E2_mdifferentiable
    (γ := γ)) z
  have hL : Derivative.normalizedDerivOfComplex (EisensteinSeries.E2 ∣[(2 : ℤ)] γ) z =
      Derivative.normalizedDerivOfComplex EisensteinSeries.E2 z - (1 / (2 * riemannZeta 2)) *
        ((2 * π * I)⁻¹ * (2 * π * I * (γ 1 0 : ℂ) * (-((γ 1 0 : ℂ) * ((denom γ z) ^ 2)⁻¹)))) := by
    rw [EisensteinSeries.E2_slash_action γ]
    have hE := (mdifferentiableAt_iff.mp (E2_mdifferentiable z)).hasDerivAt
    have hh := hE.sub ((hasDerivAtEisensteinSeries γ z).const_mul (1 / (2 * riemannZeta 2)))
    have hd : deriv ((EisensteinSeries.E2 - (1 / (2 * riemannZeta 2)) • EisensteinSeries.D2 γ) ∘
        ofComplex) (z : ℂ) = deriv (EisensteinSeries.E2 ∘ ofComplex) (z : ℂ) - 1 / (2 * riemannZeta 2) *
        (2 * π * I * (γ 1 0 : ℂ) * (-((γ 1 0 : ℂ) * ((denom γ z) ^ 2)⁻¹))) := hh.deriv
    simp only [Derivative.normalizedDerivOfComplex]
    rw [hd]
    ring
  rw [hL, EisensteinSeries.E2_slash_action γ, Pi.sub_apply, SL_slash_apply] at h2
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2] at h2
  have h3 := denomIdentity_5 E₄ γ z
  rw [riemannZeta_two] at h1 h2
  have e2 : denom γ z ^ (-2 : ℤ) = ((denom γ z) ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  have e4 : denom γ z ^ (-4 : ℤ) = ((denom γ z) ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have e22 : denom γ z ^ (-(2 + 2) : ℤ) = ((denom γ z) ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  rw [e2] at h1
  rw [e22] at h2
  rw [e4] at h3 ⊢
  push_cast at h2
  unfold cartanMatrixIdentity
  exact detIdentity_6 (c := ((γ 1 0 : ℤ) : ℂ)) hd0Impl (by linear_combination h1) (by linear_combination h2) (by linear_combination h3)

theorem univIdentityIdentity (γ : SL(2, ℤ)) : univIdentity_2 ∣[(6 : ℤ)] γ = univIdentity_2 := by
  funext z
  rw [SL_slash_apply]
  have hs := congrFun (Derivative.serreDerivative_slash_invariant (k := ((4 : ℕ) : ℤ))
    (ModularFormClass.holo E₄) (γ := γ) (modularFormSLSlashEq E₄ γ)) z
  rw [SL_slash_apply, Derivative.serreDerivative_apply, Derivative.serreDerivative_apply] at hs
  have h6Impl := denomIdentity_5 E₆ γ z
  unfold univIdentity_2
  push_cast at hs h6Impl ⊢
  norm_num at hs h6Impl ⊢
  linear_combination hs + h6Impl / 3

theorem mDiff_15 : MDiff cartanMatrixIdentity := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have a := UpperHalfPlane.mdifferentiable_iff.mp (Derivative.normalizedDerivOfComplex_mdifferentiable E2_mdifferentiable)
  have b := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  have c := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  exact a.sub (((b.pow 2).sub c).div_const 12)

theorem tendstoEisensteinSeries : Tendsto EisensteinSeries.E2 atImInfty (𝓝 1) := by
  have h := tendstoAtImInfty_9 periodicEisensteinSeries differentiableAtCuspFunction
  rwa [cuspFunctionEqOne] at h

theorem tendstoAtImInfty_3 {k : ℕ} (hk : 3 ≤ k) (hk2Impl : Even k) : Tendsto (⇑(E hk)) atImInfty (𝓝 1) := by
  have h := tendstoAtImInfty_9 (periodicOfComplex_2 (E hk)) (differentiableAtCuspFunction_2 (E hk))
  rwa [cuspFunctionEqOne_2 hk hk2Impl] at h

theorem tendstoAtImInfty_8 : Tendsto cartanMatrixIdentity atImInfty (𝓝 0) := by
  have h := (tendstoDerivative periodicEisensteinSeries differentiableAtCuspFunction).sub
    (((tendstoEisensteinSeries.pow 2).sub (tendstoAtImInfty_3 (k := 4) (by norm_num) ⟨2, rfl⟩)).div_const 12)
  rw [show (0 : ℂ) = 0 - (1 ^ 2 - 1) / 12 by norm_num]
  exact h

theorem sLSlashApplyDerivativeEq (γ : SL(2, ℤ)) : continuousLinearMapInProof ∣[(8 : ℤ)] γ = continuousLinearMapInProof := by
  funext z
  rw [SL_slash_apply]
  have hs := congrFun (Derivative.serreDerivative_slash_invariant (k := ((6 : ℕ) : ℤ))
    (ModularFormClass.holo E₆) (γ := γ) (modularFormSLSlashEq E₆ γ)) z
  rw [SL_slash_apply, Derivative.serreDerivative_apply, Derivative.serreDerivative_apply] at hs
  have h4 := denomIdentity_5 E₄ γ z
  unfold continuousLinearMapInProof
  push_cast at hs h4 ⊢
  norm_num at hs h4 ⊢
  have hPowIdentity_956 := congrArg (fun x : ℂ => x ^ 2) h4
  linear_combination hs + hPowIdentity_956 / 2

theorem mDiffUnivIdentity : MDiff univIdentity_2 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have a := UpperHalfPlane.mdifferentiable_iff.mp
    (Derivative.normalizedDerivOfComplex_mdifferentiable (ModularFormClass.holo E₄))
  have b := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  have c := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  have e := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₆)
  exact (a.sub ((b.const_mul (4 * 12⁻¹)).mul c)).add (e.div_const 3)

theorem mDiff_16 : MDiff continuousLinearMapInProof := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have a := UpperHalfPlane.mdifferentiable_iff.mp
    (Derivative.normalizedDerivOfComplex_mdifferentiable (ModularFormClass.holo E₆))
  have b := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  have c := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  have e := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₆)
  exact (a.sub ((b.const_mul (6 * 12⁻¹)).mul e)).add ((c.pow 2).div_const 2)

theorem tendstoAtImInfty_6 : Tendsto (⇑E₄) atImInfty (𝓝 1) := tendstoAtImInfty_3 _ ⟨2, rfl⟩

theorem tendstoAtImInfty_4 : Tendsto (⇑E₆) atImInfty (𝓝 1) := tendstoAtImInfty_3 _ ⟨3, rfl⟩

theorem tendstoUnivIdentity : Tendsto univIdentity_2 atImInfty (𝓝 0) := by
  have h := ((tendstoDerivative (periodicOfComplex_2 E₄) (differentiableAtCuspFunction_2 E₄)).sub
    ((tendstoEisensteinSeries.const_mul (4 * 12⁻¹)).mul tendstoAtImInfty_6)).add (tendstoAtImInfty_4.div_const 3)
  rw [show (0 : ℂ) = 0 - 4 * 12⁻¹ * 1 * 1 + 1 / 3 by norm_num]
  exact h

theorem tendstoAtImInfty_7 : Tendsto continuousLinearMapInProof atImInfty (𝓝 0) := by
  have h := ((tendstoDerivative (periodicOfComplex_2 E₆) (differentiableAtCuspFunction_2 E₆)).sub
    ((tendstoEisensteinSeries.const_mul (6 * 12⁻¹)).mul tendstoAtImInfty_4)).add ((tendstoAtImInfty_6.pow 2).div_const 2)
  rw [show (0 : ℂ) = 0 - 6 * 12⁻¹ * 1 * 1 + 1 ^ 2 / 2 by norm_num]
  exact h

theorem valueEqZero_1098 : cartanMatrixIdentity = 0 := gEqZero_15 (k := 4) (by norm_num) cartanMatrixIdentity sLSlashApplyDenomEq mDiff_15 tendstoAtImInfty_8

theorem univIdentityEqZero : univIdentity_2 = 0 := gEqZero_15 (k := 6) (by norm_num) univIdentity_2 univIdentityIdentity mDiffUnivIdentity tendstoUnivIdentity

theorem valueEqZero_1244 : continuousLinearMapInProof = 0 := gEqZero_15 (k := 8) (by norm_num) continuousLinearMapInProof sLSlashApplyDerivativeEq mDiff_16 tendstoAtImInfty_7

theorem univIdentityZeroApply : MvPolynomialTotalDegreeCondition_10 := by
  intro τ
  have a := congrFun valueEqZero_1098 τ
  have b := congrFun univIdentityEqZero τ
  have c := congrFun valueEqZero_1244 τ
  simp only [cartanMatrixIdentity, univIdentity_2, continuousLinearMapInProof, Pi.zero_apply] at a b c
  exact ⟨by linear_combination a, by linear_combination b, by linear_combination c⟩

theorem analyticOnNhdIdentity_7 (f : IooCarrier → ℂ) :
    f ∈ subringInProof_2 ↔ ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Set.Ioo 0 1) ∧ ∀ t : IooCarrier, f t = F t := Iff.rfl

theorem ofComplexAnalyticAtMem {φ : ℍ → ℂ} (hφ : MDiff φ) {z : IooCarrier → ℂ} (hzAImpl : z ∈ subringInProof_2)
    (hz : ∀ s, 0 < (z s).im) : (fun s => φ ⟨z s, hz s⟩) ∈ subringInProof_2 := by
  rw [analyticOnNhdIdentity_7] at hzAImpl ⊢
  obtain ⟨F, hF, iooCarrier_4⟩ := hzAImpl
  refine ⟨fun u => (φ ∘ ofComplex) (F u), ?_, ?_⟩
  · intro u hu
    have hFu : 0 < (F u).im := by rw [← show z ⟨u, hu⟩ = F u from iooCarrier_4 ⟨u, hu⟩]; exact hz _
    have hA : AnalyticAt ℂ (φ ∘ ofComplex) (F u) :=
      (UpperHalfPlane.mdifferentiable_iff.mp hφ).analyticOnNhd isOpen_upperHalfPlaneSet (F u) hFu
    exact (hA.restrictScalars (𝕜 := ℝ)).comp (hF u hu)
  · intro t
    simp only [Function.comp_apply]
    rw [← iooCarrier_4 t, ofComplex_apply_of_im_pos (hz t)]

theorem derivIdentity_4 {f : IooCarrier → ℂ} {H : ℝ → ℂ} (hH : ∀ t : IooCarrier, f t = H t) (s : IooCarrier) :
    vandermondeGtDet f s = deriv H s := by
  unfold vandermondeGtDet
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [isOpen_Ioo.mem_nhds s.2] with t ht
  rw [ioo, dif_pos ht, hH]

theorem hasDerivAtGtOfComplex_2 {φ : ℍ → ℂ} (hφ : MDiff φ) {F : ℝ → ℂ} {u : ℝ}
    (hF : AnalyticAt ℝ F u) (hFu : 0 < (F u).im) :
    HasDerivAt (fun v => (φ ∘ ofComplex) (F v))
      (2 * π * I * Derivative.normalizedDerivOfComplex φ ⟨F u, hFu⟩ * deriv F u) u := by
  have h1 : DifferentiableAt ℂ (φ ∘ ofComplex) (F u) :=
    UpperHalfPlane.mdifferentiableAt_iff.mp (hφ ⟨F u, hFu⟩)
  have h2 := h1.hasDerivAt.comp u hF.differentiableAt.hasDerivAt
  have h3 : deriv (φ ∘ ofComplex) (F u) =
      2 * π * I * Derivative.normalizedDerivOfComplex φ ⟨F u, hFu⟩ := by
    simp only [Derivative.normalizedDerivOfComplex]
    rw [← mul_assoc, mul_inv_cancel₀ mulNeZero_10, one_mul]
  rw [← h3]
  exact h2

theorem derivativeIdentity_60 {φ : ℍ → ℂ} (hφ : MDiff φ) {z : IooCarrier → ℂ} {F : ℝ → ℂ}
    (hF : AnalyticOnNhd ℝ F (Set.Ioo 0 1)) (iooCarrier_4 : ∀ t : IooCarrier, z t = F t) (hz : ∀ s, 0 < (z s).im)
    (s : IooCarrier) :
    vandermondeGtDet (fun s => φ ⟨z s, hz s⟩) s =
      2 * π * I * Derivative.normalizedDerivOfComplex φ ⟨z s, hz s⟩ * deriv F s := by
  have hH : ∀ t : IooCarrier, φ ⟨z t, hz t⟩ = (φ ∘ ofComplex) (F t) := fun t => by
    simp only [Function.comp_apply]
    rw [← iooCarrier_4 t, ofComplex_apply_of_im_pos (hz t)]
  have hFs : 0 < (F s).im := by rw [← iooCarrier_4 s]; exact hz s
  rw [derivIdentity_4 (f := fun s => φ ⟨z s, hz s⟩) (H := fun v => (φ ∘ ofComplex) (F v)) hH s,
    (hasDerivAtGtOfComplex_2 hφ (hF s s.2) hFs).deriv]
  have he : (⟨F s, hFs⟩ : ℍ) = ⟨z s, hz s⟩ := UpperHalfPlane.ext (iooCarrier_4 s).symm
  rw [he]

theorem powNeZero_7 (τ : ℍ) : E₄ τ ^ 3 - E₆ τ ^ 2 ≠ 0 := fun h =>
  discriminant_ne_zero τ (by rw [discriminant_eq_E₄_cube_sub_E₆_sq, h, zero_div])

theorem powIdentity_160 (τ : ℍ) : JInvariantUnlikelyIntersections.discriminantInProof τ = 1728 * E₄ τ ^ 3 / (E₄ τ ^ 3 - E₆ τ ^ 2) := by
  simp only [JInvariantUnlikelyIntersections.discriminantInProof]
  rw [discriminant_eq_E₄_cube_sub_E₆_sq, div_div_eq_mul_div]
  ring

theorem differentiableOnStrictBound_4 : DifferentiableOn ℂ UnlikelyIntersections.upperHalfPlaneOfComplex {w : ℂ | 0 < w.im} := by
  have a := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  have b := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₆)
  refine (((a.pow 3).const_mul 1728).div ((a.pow 3).sub (b.pow 2)) ?_).congr ?_
  · intro w _
    exact powNeZero_7 (ofComplex w)
  · intro w hw
    change UnlikelyIntersections.upperHalfPlaneOfComplex w = 1728 * E₄ (ofComplex w) ^ 3 / (E₄ (ofComplex w) ^ 3 - E₆ (ofComplex w) ^ 2)
    rw [UnlikelyIntersections.upperHalfPlaneOfComplex, dif_pos (show 0 < w.im from hw), powIdentity_160, ofComplex_apply_of_im_pos hw]

theorem cDistinct_29 (c : ℂ) : ∃ τ : ℍ, JInvariantUnlikelyIntersections.discriminantInProof τ ≠ c := by
  by_contra h
  push Not at h
  have h1 : Tendsto (fun τ : ℍ => E₄ τ ^ 3) atImInfty (𝓝 1) := by simpa using tendstoAtImInfty_6.pow 3
  have h2 : Tendsto (fun τ : ℍ => E₄ τ ^ 3) atImInfty (𝓝 (c * (1 ^ 3 - 1 ^ 2) / 1728)) := by
    refine ((((tendstoAtImInfty_6.pow 3).sub (tendstoAtImInfty_4.pow 2)).const_mul c).div_const 1728).congr
      (fun τ => ?_)
    have h3 := h τ
    rw [powIdentity_160] at h3
    rw [← h3]
    field_simp [powNeZero_7 τ]
  have h4 := tendsto_nhds_unique h1 h2
  norm_num at h4

theorem cDistinct_14 (finsuppStrictBound : ℂ) (hw0 : 0 < finsuppStrictBound.im) (c : ℂ) : ∀ᶠ w in 𝓝[≠] finsuppStrictBound, UnlikelyIntersections.upperHalfPlaneOfComplex w ≠ c := by
  by_contra h
  rw [Filter.not_eventually] at h
  simp only [ne_eq, not_not] at h
  have hEqImpl := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (differentiableOnStrictBound_4.analyticOnNhd isOpen_upperHalfPlaneSet) analyticOnNhd_const
    (convex_halfSpace_im_gt 0).isPreconnected hw0 h
  obtain ⟨τ, hτ⟩ := cDistinct_29 c
  apply hτ
  have h5 := hEqImpl (show 0 < (τ : ℂ).im from τ.im_pos)
  simp only [UnlikelyIntersections.upperHalfPlaneOfComplex, dif_pos (show 0 < (τ : ℂ).im from τ.im_pos)] at h5
  exact h5

theorem pushNotNe_2 (z : IooCarrier → ℂ) (hzAImpl : z ∈ subringInProof_2) (hz : ∀ s, 0 < (z s).im) :
    (∃ s s' : IooCarrier, z s ≠ z s') → ∃ s s' : IooCarrier, UnlikelyIntersections.upperHalfPlaneOfComplex (z s) ≠ UnlikelyIntersections.upperHalfPlaneOfComplex (z s') := by
  rw [analyticOnNhdIdentity_7] at hzAImpl
  obtain ⟨F, hF, iooCarrier_4⟩ := hzAImpl
  rintro ⟨s1, s2, hNeInProof⟩
  by_contra hcon
  push Not at hcon
  apply hNeInProof
  have hFu : 0 < (F s1).im := by rw [← iooCarrier_4 s1]; exact hz s1
  have evalIdentity_510 : ∃ᶠ u in 𝓝[≠] (s1 : ℝ), F u = F s1 := by
    by_contra hnfImpl
    rw [Filter.not_frequently] at hnfImpl
    have hJImpl := cDistinct_14 (F s1) hFu (UnlikelyIntersections.upperHalfPlaneOfComplex (z s1))
    have hT : Tendsto F (𝓝[≠] (s1 : ℝ)) (𝓝[≠] (F s1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hF s1 s1.2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hnfImpl
    have h1 := hT.eventually hJImpl
    have h2 : ∀ᶠ u in 𝓝[≠] (s1 : ℝ), u ∈ Set.Ioo (0 : ℝ) 1 :=
      eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioo.mem_nhds s1.2)
    obtain ⟨u, hu1, hu2⟩ := (h1.and h2).exists
    have h3 := hcon ⟨u, hu2⟩ s1
    rw [iooCarrier_4 ⟨u, hu2⟩] at h3
    exact hu1 h3
  have hconst := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hF analyticOnNhd_const
    isPreconnected_Ioo s1.2 evalIdentity_510
  rw [iooCarrier_4 s1, iooCarrier_4 s2]
  exact (hconst s2.2).symm

end

end UnlikelyIntersections.Z.E2SlashActionHasDerivAtDenomZpowTheory

namespace UnlikelyIntersections.Z

open UpperHalfPlane hiding I
open Real Complex ModularForm E2SlashActionHasDerivAtDenomZpowTheory

theorem derivativeInProof_6 : UnlikelyIntersections.Z.MvPolynomialTotalDegreeCondition_10 := univIdentityZeroApply

theorem e2MdifferentiableModularFormClass : UnlikelyIntersections.Z.MatrixMvPolynomialCondition_3 := by
  intro z hzAImpl hz
  have hAdjoinEqHspan := hzAImpl
  rw [analyticOnNhdIdentity_7] at hAdjoinEqHspan
  obtain ⟨F, hF, iooCarrier_4⟩ := hAdjoinEqHspan
  refine ⟨?_, ofComplexAnalyticAtMem E2_mdifferentiable hzAImpl hz, ofComplexAnalyticAtMem (ModularFormClass.holo E₄) hzAImpl hz,
    ofComplexAnalyticAtMem (ModularFormClass.holo E₆) hzAImpl hz, ?_, pushNotNe_2 z hzAImpl hz⟩
  · rw [analyticOnNhdIdentity_7]
    refine ⟨fun u => 2 * π * I / 12 * F u, fun u hu => analyticAt_const.mul (hF u hu), fun t => ?_⟩
    simp only [iooCarrier_4 t]
    ring
  · intro s
    dsimp only
    have hP := derivativeIdentity_60 E2_mdifferentiable hF iooCarrier_4 hz s
    have hQ := derivativeIdentity_60 (ModularFormClass.holo E₄) hF iooCarrier_4 hz s
    have hR := derivativeIdentity_60 (ModularFormClass.holo E₆) hF iooCarrier_4 hz s
    have ht : vandermondeGtDet (fun s => 2 * π * I * z s / 12) s = 2 * π * I / 12 * deriv F s := by
      rw [derivIdentity_4 (f := fun s => 2 * π * I * z s / 12) (H := fun u => 2 * π * I / 12 * F u) (fun t => by simp only [iooCarrier_4 t]; ring) s]
      exact ((hF s s.2).differentiableAt.hasDerivAt.const_mul _).deriv
    obtain ⟨r1, r2, addBound⟩ := derivativeInProof_6 ⟨z s, hz s⟩
    rw [hP, hQ, hR, ht, r1, r2, addBound]
    refine ⟨by ring, by ring, by ring, fun h => powNeZero_7 ⟨z s, hz s⟩ (sub_eq_zero.mpr h), ?_⟩
    simp only [UnlikelyIntersections.jInvariant, UnlikelyIntersections.upperHalfPlaneOfComplex, dif_pos (hz s), powIdentity_160]

end UnlikelyIntersections.Z
