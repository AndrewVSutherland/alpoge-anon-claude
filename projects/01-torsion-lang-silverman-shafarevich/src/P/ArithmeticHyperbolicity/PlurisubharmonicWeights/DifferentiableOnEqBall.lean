import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.ValueNonneg

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.AnalyticAtLogFderivSubTheory

private lemma normIdentity_3 {N : ℕ} (c : ℂ) (v : Space N) : detIdentity (c • v) = ‖c‖ ^ 2 * detIdentity v := by
  simp only [detIdentity, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma analyticAtGtDetIdentity_2 {N : ℕ} {φ : ℂ → Space N} {x : ℂ} (hφ : AnalyticAt ℂ φ x) :
    AnalyticAt ℝ (fun y => detIdentity (φ y)) x := by
  unfold detIdentity
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have hi : AnalyticAt ℝ (fun y => φ y i) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt _ |>.comp hφ).restrictScalars
  have hreImpl : AnalyticAt ℝ (fun y => (φ y i).re) x := (Complex.reCLM.analyticAt _).comp hi
  have himImpl : AnalyticAt ℝ (fun y => (φ y i).im) x := (Complex.imCLM.analyticAt _).comp hi
  have : (fun y => ‖φ y i‖ ^ 2) = fun y => (φ y i).re * (φ y i).re + (φ y i).im * (φ y i).im := by
    funext y; rw [Complex.sq_norm, Complex.normSq_apply]
  rw [this]
  exact (hreImpl.mul hreImpl).add (himImpl.mul himImpl)

private lemma contDiffGt {N : ℕ} : ContDiff ℝ 2 (detIdentity : Space N → ℝ) := by
  unfold detIdentity
  refine ContDiff.sum fun i _ => ?_
  exact (contDiff_norm_sq ℝ).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) i).contDiff

private lemma arithmeticPos_2 {N : ℕ} {v : Space N} (hvImpl : v ≠ 0) : 0 < detIdentity v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; exact hvImpl (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  unfold detIdentity
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))

private lemma fderivIdentity_7 {f₁ f₂ : ℂ → ℝ} {z : ℂ} (h₁ : ContDiffAt ℝ 2 f₁ z) (h₂ : ContDiffAt ℝ 2 f₂ z)
    (v : ℂ) : fderivInProof (f₁ - f₂) z v = fderivInProof f₁ z v - fderivInProof f₂ z v := by
  have e : fderiv ℝ (f₁ - f₂) =ᶠ[𝓝 z] fderiv ℝ f₁ - fderiv ℝ f₂ := by
    filter_upwards [h₁.eventually (by simp), h₂.eventually (by simp)] with y hy₁ hy₂
    exact fderiv_sub (hy₁.differentiableAt (by norm_num)) (hy₂.differentiableAt (by norm_num))
  have d₁ : DifferentiableAt ℝ (fderiv ℝ f₁) z :=
    (h₁.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have d₂ : DifferentiableAt ℝ (fderiv ℝ f₂) z :=
    (h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have : fderiv ℝ (fderiv ℝ (f₁ - f₂)) z = fderiv ℝ (fderiv ℝ f₁) z - fderiv ℝ (fderiv ℝ f₂) z := by
    rw [e.fderiv_eq]; exact fderiv_sub d₁ d₂
  simp only [fderivInProof, this]
  simp
  ring

private lemma fderivEqC (hL : SpaceContDiffAtCondition) (c d : ℝ) (z : ℂ) :
    fderivInProof ((fun t : ℝ => c * (t - d)) ∘ fun y : ℂ => ‖y‖ ^ 2) z 1 = c := by
  have hsmImpl : ContDiffAt ℝ 2 (fun y : ℂ => ‖y‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
  have hχ : ContDiffAt ℝ 2 (fun t : ℝ => c * (t - d)) (‖z‖ ^ 2) := by fun_prop
  rw [hL.2.2.1 ℂ (fun t : ℝ => c * (t - d)) (fun y : ℂ => ‖y‖ ^ 2) z 1 hsmImpl hχ]
  have hd : deriv (fun t : ℝ => c * (t - d)) = fun _ => c := by
    funext t
    have : HasDerivAt (fun t : ℝ => c * (t - d)) (c * 1) t := ((hasDerivAt_id t).sub_const d).const_mul c
    simp [this.deriv]
  have emb : (fun y : ℂ => ‖y‖ ^ 2) = (detIdentity : Space 1 → ℝ) ∘
      (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℂ ℂ) := by
    funext y; simp [detIdentity]
  have hl : fderivInProof (fun y : ℂ => ‖y‖ ^ 2) z 1 = 1 := by
    rw [emb, hL.2.1 ℂ (Space 1) detIdentity _ z 1 (contDiffGt.contDiffAt)
      (ContinuousLinearMap.analyticAt _ _), (hL.2.2.2 1 _ _).1, ContinuousLinearMap.fderiv]
    simp [detIdentity]
  rw [hd, hl]
  simp

theorem differentiableOnEqBall (hL : SpaceContDiffAtCondition) (hG : DepLamAllDepData) (hBallMembership : AnalyticOnNhdSphereCondition_2) {N : ℕ}
    {S : Set (Space N)} (hS : 0 ∉ S) {r R B : ℝ} (hr : 0 < r) (hrR : r < R) (hB : 0 ≤ B) {g : ℂ → Space N}
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hgSImpl : ∀ z ∈ ball (0 : ℂ) R, g z ∈ S)
    (hBallMembership_7 : ∀ z ∈ ball (0 : ℂ) R, measurableEqCons (g z) (deriv g z) ≤ B) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 r) ∧ (h 0).im = 0 ∧ ∀ z ∈ ball (0 : ℂ) r,
      Real.exp (-(B + 1) * r ^ 2) ≤ detIdentity (exp (h z) • g z) ∧ detIdentity (exp (h z) • g z) ≤ N := by
  have hclImpl : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have hgA : AnalyticOnNhd ℂ g (ball 0 R) := hg.analyticOnNhd isOpen_ball
  have hg0 : ∀ z ∈ ball (0 : ℂ) R, g z ≠ 0 := fun z hz h0 => hS (h0 ▸ hgSImpl z hz)
  have hGPos : ∀ z ∈ ball (0 : ℂ) R, 0 < detIdentity (g z) := fun z hz => arithmeticPos_2 (hg0 z hz)
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set f : ℂ → ℂ := fun ζ => ((-(1 / 2) * Real.log (detIdentity (g ((r : ℂ) * ζ))) : ℝ) : ℂ) with eNNReal_17
  have hmem : ∀ ζ ∈ sphere (0 : ℂ) 1, (r : ℂ) * ζ ∈ ball (0 : ℂ) R := by
    intro ζ hζ
    rw [mem_sphere_zero_iff_norm] at hζ
    rw [mem_ball_zero_iff, norm_mul, hζ, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one]
    exact hrR
  have hfA : AnalyticOnNhd ℝ f (sphere 0 1) := by
    intro ζ hζ
    have h1 : AnalyticAt ℂ (fun ζ => g ((r : ℂ) * ζ)) ζ :=
      (hgA _ (hmem ζ hζ)).comp (f := fun ζ : ℂ => (r : ℂ) * ζ) (by fun_prop)
    have h3 : AnalyticAt ℝ (fun ζ => Real.log (detIdentity (g ((r : ℂ) * ζ)))) ζ :=
      (_root_.analyticAt_log (hGPos _ (hmem ζ hζ))).comp
        (f := fun ζ => detIdentity (g ((r : ℂ) * ζ))) (analyticAtGtDetIdentity_2 h1)
    exact (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul h3)
  obtain ⟨a, b, ha, hb, hab⟩ := hBallMembership f hfA
  set h₀ : ℂ → ℂ := fun z => a (z / r) + b (z / r) with hh₀
  set h : ℂ → ℂ := fun z => h₀ z - ((h₀ 0).im : ℂ) * I with hh
  have hdiff : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ h z := by
    intro z hz
    have hz' : z / r ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff] at hz ⊢
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_one hr]; exact hz
    have hq : DifferentiableAt ℂ (fun z : ℂ => z / r) z := by fun_prop
    exact (((ha _ hz').differentiableAt.comp z hq).add
      ((hb _ hz').differentiableAt.comp z hq)).sub_const _
  have hreImpl : ∀ z ∈ sphere (0 : ℂ) r, (h z).re = -(1 / 2) * Real.log (detIdentity (g z)) := by
    intro z hz
    have hz1Impl : z / r ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm] at hz ⊢
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, hz, div_self hr.ne']
    have e := congrArg Complex.re (hab _ hz1Impl)
    have hDistLeE : (r : ℂ) * (z / r) = z := by field_simp
    simp only [eNNReal_17, hDistLeE, Complex.ofReal_re, Complex.add_re, Complex.star_def,
      Complex.conj_re] at e
    simp only [hh, hh₀, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linarith
  set G : ℂ → Space N := fun z => exp (h z) • g z with circleMapInProof_7
  have hgd : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ g z := fun z hz =>
    hg.differentiableAt (isOpen_ball.mem_nhds (hclImpl hz))
  have differentiableAtInProof_33 : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ G z := fun z hz =>
    ((hdiff z hz).cexp).smul (hgd z hz)
  have hDifferentiableOnIdentity_5 : DifferentiableOn ℂ G (ball 0 r) := fun z hz =>
    (differentiableAtInProof_33 z (ball_subset_closedBall hz)).differentiableWithinAt
  have hDetIdentityEqExp : ∀ z, detIdentity (G z) = Real.exp (2 * (h z).re) * detIdentity (g z) := by
    intro z
    rw [circleMapInProof_7, normIdentity_3, Complex.norm_exp, ← Real.exp_nat_mul]
    norm_num
  have hMatrixIdentity_2 : ∀ z ∈ closedBall (0 : ℂ) r, 0 < detIdentity (G z) := fun z hz => by
    rw [hDetIdentityEqExp]; exact mul_pos (Real.exp_pos _) (hGPos z (hclImpl hz))
  have hSphereMembership_2 : ∀ z ∈ sphere (0 : ℂ) r, detIdentity (G z) = 1 := by
    intro z hz
    have hp := hGPos z (hclImpl (sphere_subset_closedBall hz))
    rw [hDetIdentityEqExp, hreImpl z hz, show 2 * (-(1 / 2) * Real.log (detIdentity (g z))) = -Real.log (detIdentity (g z)) by ring,
      Real.exp_neg, Real.exp_log hp, inv_mul_cancel₀ hp.ne']
  have hcoord : ∀ i, ∀ z ∈ ball (0 : ℂ) r, ‖G z i‖ ≤ 1 := by
    intro i z hz
    have hD : DiffContOnCl ℂ (fun z => G z i) (ball 0 r) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball 0 hr.ne']
      intro w hw
      exact (differentiableAt_pi.1 (differentiableAtInProof_33 w hw) i).differentiableWithinAt
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hD (fun w hw => ?_)
      (subset_closure hz)
    rw [frontier_ball 0 hr.ne'] at hw
    have h1 : ‖G w i‖ ^ 2 ≤ detIdentity (G w) := Finset.single_le_sum (f := fun j => ‖G w j‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i)
    rw [hSphereMembership_2 w hw] at h1
    nlinarith [norm_nonneg (G w i)]
  set v : ℂ → ℝ := (fun z => Real.log (detIdentity (G z))) -
    ((fun t : ℝ => (B + 1) * (t - r ^ 2)) ∘ fun y : ℂ => ‖y‖ ^ 2) with gramSchmidtNormedInProof_2
  have hsecImpl : ∀ z, ContDiffAt ℝ 2 ((fun t : ℝ => (B + 1) * (t - r ^ 2)) ∘ fun y : ℂ => ‖y‖ ^ 2) z :=
    fun z => ((contDiff_const.mul (contDiff_id.sub contDiff_const)).comp (contDiff_norm_sq ℝ)).contDiffAt
  have hOneBound_24 : ∀ z ∈ ball (0 : ℂ) r, ContDiffAt ℝ 2 (fun z => Real.log (detIdentity (G z))) z := by
    intro z hz
    have hCoeffMemSubring : ContDiffAt ℝ 2 G z :=
      ((hDifferentiableOnIdentity_5.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz)).restrict_scalars ℝ
    exact (contDiffGt.contDiffAt.comp z hCoeffMemSubring).log (hMatrixIdentity_2 z (ball_subset_closedBall hz)).ne'
  have hvc : ∀ z ∈ ball (0 : ℂ) r, ContDiffAt ℝ 2 v z := fun z hz => (hOneBound_24 z hz).sub (hsecImpl z)
  have hneg : ∀ z ∈ ball (0 : ℂ) r, fderivInProof v z 1 < 0 := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have hDetIdentityDistinct : G z ≠ 0 := fun h0 => by simpa [h0, detIdentity] using hMatrixIdentity_2 z hz'
    rw [gramSchmidtNormedInProof_2, fderivIdentity_7 (hOneBound_24 z hz) (hsecImpl z), fderivEqC hL]
    have hc2Impl : ContDiffAt ℝ 2 (fun w : Space N => Real.log (detIdentity w)) (G z) :=
      contDiffGt.contDiffAt.log (hMatrixIdentity_2 z hz').ne'
    have hAnalyticAtEqAnalyticOnNhd : AnalyticAt ℂ G z := hDifferentiableOnIdentity_5.analyticOnNhd isOpen_ball z hz
    have e1 := hL.2.1 ℂ (Space N) (fun w : Space N => Real.log (detIdentity w)) G z 1 hc2Impl hAnalyticAtEqAnalyticOnNhd
    have e2 := (((hG N 0).2 (G z) hDetIdentityDistinct).2 (fderiv ℂ G z 1)).1
    have hderImpl : HasDerivAt G (exp (h z) • deriv g z + (exp (h z) * deriv h z) • g z) z :=
      ((hdiff z hz').hasDerivAt.cexp).smul (hgd z hz').hasDerivAt
    have e3Impl : fderiv ℂ G z 1 = exp (h z) • deriv g z + (exp (h z) * deriv h z) • g z :=
      hderImpl.deriv
    have e4 := (((hG N 0).2 (g z) (hg0 z (hclImpl hz'))).2 (deriv g z)).2.2.2 (exp (h z))
      (exp (h z) * deriv h z) (exp_ne_zero _)
    have e5 : fderivInProof (fun z => Real.log (detIdentity (G z))) z 1 = measurableEqCons (g z) (deriv g z) := by
      change fderivInProof ((fun w : Space N => Real.log (detIdentity w)) ∘ G) z 1 = _
      rw [e1, e2, e3Impl]; exact e4
    rw [e5]
    linarith [hBallMembership_7 z (hclImpl hz')]
  have hbdImpl : ∀ z ∈ sphere (0 : ℂ) r, 0 ≤ v z := by
    intro z hz
    have hn : ‖z‖ = r := by simpa using hz
    simp [gramSchmidtNormedInProof_2, hSphereMembership_2 z hz, hn]
  have hcont : ContinuousOn v (closedBall 0 r) := by
    have hCoeffMemSubring : ContinuousOn G (closedBall 0 r) := fun z hz => (differentiableAtInProof_33 z hz).continuousAt.continuousWithinAt
    refine ContinuousOn.sub ?_ ?_
    · exact ((contDiffGt.continuous.comp_continuousOn hCoeffMemSubring)).log (fun z hz => (hMatrixIdentity_2 z hz).ne')
    · exact ((continuous_const.mul (continuous_id.sub continuous_const)).comp
        (continuous_norm.pow 2)).continuousOn
  have hminImpl := IsLocalMinIsLocalMaxOfDerivDerivTheory.valueNonneg_278 hvc hcont hneg hbdImpl
  refine ⟨h, fun z hz => (hdiff z (ball_subset_closedBall hz)).differentiableWithinAt, by simp [hh],
    fun z hz => ⟨?_, ?_⟩⟩
  · have hz' := ball_subset_closedBall hz
    have h0 := hminImpl z hz'
    simp only [gramSchmidtNormedInProof_2, Pi.sub_apply, Function.comp_apply] at h0
    have hle : -(B + 1) * r ^ 2 ≤ Real.log (detIdentity (G z)) := by nlinarith [norm_nonneg z]
    calc Real.exp (-(B + 1) * r ^ 2) ≤ Real.exp (Real.log (detIdentity (G z))) := Real.exp_le_exp.2 hle
      _ = detIdentity (G z) := Real.exp_log (hMatrixIdentity_2 z hz')
  · change detIdentity (G z) ≤ N
    unfold detIdentity
    calc ∑ i, ‖G z i‖ ^ 2 ≤ ∑ _i : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => pow_le_one₀ (norm_nonneg _) (hcoord i z hz)
      _ = N := by simp

end Arithmetic.Hyperbolic.AnalyticAtLogFderivSubTheory
