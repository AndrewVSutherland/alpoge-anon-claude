module
public import P.SerreUniformityBounds.WeierstrassPFunction.CorollariesCondition2
public import P.SerreUniformityBounds.WeierstrassPFunction.TendstoCexp
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve Filter Topology Complex
open scoped Classical MatrixGroups ModularForm

noncomputable def expInProof_69 (j₀ : ℤ) : ℂ :=
  if j₀ = 1728 then Complex.I else Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma analyticAtUpperHalfPlane_2 {k : ℤ} (f : ModularForm 𝒮ℒ k) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (fun w ↦ f (UpperHalfPlane.ofComplex w)) z :=
  DifferentiableOn.analyticAt (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f))
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)

private lemma upperHalfPlaneIdentity_5 {k : ℕ} (f : ModularForm 𝒮ℒ k) {a b c d : ℤ}
    (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    f (UpperHalfPlane.ofComplex (corollariesInProof_18 a b c d z)) =
      (c * z + d) ^ k * f (UpperHalfPlane.ofComplex z) := by
  let γ : SL(2, ℤ) := ⟨!![a, b; c, d], by simp [Matrix.det_fin_two_of, h]⟩
  let w : UpperHalfPlane := ⟨z, hz⟩
  have hγ : ((γ • w : UpperHalfPlane) : ℂ) = corollariesInProof_18 a b c d z := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [γ, w, corollariesInProof_18]
  have h1 : UpperHalfPlane.ofComplex (corollariesInProof_18 a b c d z) = γ • w := by
    rw [← hγ]; exact UpperHalfPlane.ofComplex_apply _
  have h2 : UpperHalfPlane.ofComplex z = w := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  rw [h1, h2, ModularGroup.sl_moeb,
    SlashInvariantForm.slash_action_eqn' f (⟨γ, rfl⟩ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ) w, ← zpow_natCast]
  congr 2

private lemma modularFormNeZero_5 (z : ℂ) :
    ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 -
      ModularForm.E₆ (UpperHalfPlane.ofComplex z) ^ 2 ≠ 0 := by
  intro h
  have := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (UpperHalfPlane.ofComplex z)
  rw [h, zero_div] at this
  exact ModularForm.discriminant_ne_zero _ this

private lemma analyticAtIdentity_6 {h : ℂ → ℂ} {z₀ : ℂ} (hh : AnalyticAt ℂ h z₀) (h0 : h z₀ ≠ 0)
    {n : ℕ} (hn : n ≠ 0) : ∃ s : ℂ → ℂ, AnalyticAt ℂ s z₀ ∧ ∀ z, s z ^ n = h z := by
  refine ⟨fun z ↦ h z₀ ^ (n⁻¹ : ℂ) * (h z / h z₀) ^ (n⁻¹ : ℂ), ?_, fun z ↦ ?_⟩
  · refine analyticAt_const.mul ((hh.div analyticAt_const h0).cpow analyticAt_const ?_)
    simp only [Pi.div_apply, div_self h0]
    exact Complex.one_mem_slitPlane
  · rw [mul_pow, Complex.cpow_nat_inv_pow _ hn, Complex.cpow_nat_inv_pow _ hn]
    field_simp

private lemma derivNeZero {z : ℂ} (hz : 0 < z.im)
    (h : ModularForm.E₆ (UpperHalfPlane.ofComplex z) = 0) :
    deriv (fun w ↦ ModularForm.E₆ (UpperHalfPlane.ofComplex w)) z ≠ 0 := by
  intro h0
  have hD := congr_fun Derivative.normalizedDerivOfComplex_E₆ ⟨z, hz⟩
  have hz' : UpperHalfPlane.ofComplex z = ⟨z, hz⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  rw [hz'] at h
  have hd : deriv (⇑ModularForm.E₆ ∘ UpperHalfPlane.ofComplex) z = 0 := h0
  simp only [Derivative.normalizedDerivOfComplex, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply,
    Pi.pow_apply, smul_eq_mul, h] at hD
  change (2 * Real.pi * I)⁻¹ * deriv (⇑ModularForm.E₆ ∘ UpperHalfPlane.ofComplex) z = _ at hD
  rw [hd] at hD
  have h4 : ModularForm.E₄ (⟨z, hz⟩ : UpperHalfPlane) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination 2 * hD)
  apply modularFormNeZero_5 z
  rw [hz', h4, h]
  ring

private lemma derivNeZero_2 {z : ℂ} (hz : 0 < z.im)
    (h : ModularForm.E₄ (UpperHalfPlane.ofComplex z) = 0) :
    deriv (fun w ↦ ModularForm.E₄ (UpperHalfPlane.ofComplex w)) z ≠ 0 := by
  intro h0
  have hD := congr_fun Derivative.normalizedDerivOfComplex_E₄ ⟨z, hz⟩
  have hz' : UpperHalfPlane.ofComplex z = ⟨z, hz⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  rw [hz'] at h
  have hd : deriv (⇑ModularForm.E₄ ∘ UpperHalfPlane.ofComplex) z = 0 := h0
  simp only [Derivative.normalizedDerivOfComplex, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply,
    smul_eq_mul, h] at hD
  change (2 * Real.pi * I)⁻¹ * deriv (⇑ModularForm.E₄ ∘ UpperHalfPlane.ofComplex) z = _ at hD
  rw [hd] at hD
  have h6Impl : ModularForm.E₆ (⟨z, hz⟩ : UpperHalfPlane) = 0 := by linear_combination 3 * hD
  apply modularFormNeZero_5 z
  rw [hz', h6Impl, h]
  ring

private lemma analyticAtIdentity_11 {g : ℂ → ℂ} {τ₀ : ℂ} (hg : AnalyticAt ℂ g τ₀)
    (hg0 : g τ₀ = 0) (hg1 : deriv g τ₀ ≠ 0) :
    ∃ τ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ τ 0 = τ₀ ∧ ∀ᶠ t in 𝓝 (0 : ℂ), g (τ t) = t := by
  have ha := hg.analyticAt_localInverse hg1
  have hl : hg.hasStrictDerivAt.localInverse _ _ _ hg1 (g τ₀) = τ₀ :=
    HasStrictFDerivAt.localInverse_apply_image ..
  have hr := HasStrictDerivAt.eventually_right_inverse hg.hasStrictDerivAt hg1
  rw [hg0] at ha hl hr
  exact ⟨_, ha, hl, hr⟩

private lemma analyticAtEqInstFintype {instFintypeInProof coverInProof_2 : ℕ} (F : ModularForm 𝒮ℒ instFintypeInProof) (G : ModularForm 𝒮ℒ coverInProof_2)
    (hInstFintypeNeZero : instFintypeInProof ≠ 0) {τ₀ : ℂ} (isSymmInProof_32 : 0 < τ₀.im) (hF : F (UpperHalfPlane.ofComplex τ₀) ≠ 0)
    (hG : G (UpperHalfPlane.ofComplex τ₀) = 0)
    (hG1Impl : deriv (fun w ↦ G (UpperHalfPlane.ofComplex w)) τ₀ ≠ 0) :
    ∃ τ μ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ AnalyticAt ℂ μ 0 ∧ τ 0 = τ₀ ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (τ t).im ∧ μ t ≠ 0 ∧
      μ t ^ instFintypeInProof * F (UpperHalfPlane.ofComplex (τ t)) = 6 ^ instFintypeInProof ∧
      μ t ^ coverInProof_2 * G (UpperHalfPlane.ofComplex (τ t)) = 6 ^ coverInProof_2 * t := by
  have hFa := analyticAtUpperHalfPlane_2 F isSymmInProof_32
  have hPolynomialEqZero_2 := analyticAtUpperHalfPlane_2 G isSymmInProof_32
  obtain ⟨n, hn, hnk⟩ := analyticAtIdentity_6 hFa hF hInstFintypeNeZero
  have hn0Impl : n τ₀ ≠ 0 := fun h ↦ hF (by rw [← hnk τ₀, h, zero_pow hInstFintypeNeZero])
  set g : ℂ → ℂ := fun w ↦ G (UpperHalfPlane.ofComplex w) / n w ^ coverInProof_2 with finitePlaceLog_9
  have hga : AnalyticAt ℂ g τ₀ := hPolynomialEqZero_2.div (hn.pow coverInProof_2) (pow_ne_zero _ hn0Impl)
  have hg0 : g τ₀ = 0 := by simp [g, hG]
  have hg1 : deriv g τ₀ ≠ 0 := by
    have hd : HasDerivAt g ((deriv (fun w ↦ G (UpperHalfPlane.ofComplex w)) τ₀ * n τ₀ ^ coverInProof_2 -
        G (UpperHalfPlane.ofComplex τ₀) * deriv (fun w ↦ n w ^ coverInProof_2) τ₀) / (n τ₀ ^ coverInProof_2) ^ 2) τ₀ :=
      hPolynomialEqZero_2.differentiableAt.hasDerivAt.div (hn.pow coverInProof_2).differentiableAt.hasDerivAt
        (pow_ne_zero _ hn0Impl)
    rw [hd.deriv, hG, zero_mul, sub_zero]
    exact div_ne_zero (mul_ne_zero hG1Impl (pow_ne_zero _ hn0Impl)) (pow_ne_zero _ (pow_ne_zero _ hn0Impl))
  obtain ⟨τ, valuationInProof_89, inlInProof_57, ltAddIffPosRight⟩ := analyticAtIdentity_11 hga hg0 hg1
  refine ⟨τ, fun t ↦ 6 / n (τ t), valuationInProof_89,
    analyticAt_const.div (hn.comp_of_eq valuationInProof_89 inlInProof_57) (by simpa [inlInProof_57] using hn0Impl), inlInProof_57, ?_⟩
  have hCardLeG : ContinuousAt τ 0 := valuationInProof_89.continuousAt
  have himImpl : ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (τ t).im := by
    have : ContinuousAt (fun t ↦ (τ t).im) 0 := Complex.continuous_im.continuousAt.comp hCardLeG
    exact this.eventually (lt_mem_nhds (by show 0 < (τ 0).im; rw [inlInProof_57]; exact isSymmInProof_32))
  have hnt : ∀ᶠ t in 𝓝 (0 : ℂ), n (τ t) ≠ 0 :=
    (hn.continuousAt.comp_of_eq hCardLeG inlInProof_57).eventually_ne (by simpa [inlInProof_57] using hn0Impl)
  filter_upwards [himImpl, hnt, ltAddIffPosRight] with t ht hnt hgt
  refine ⟨ht, div_ne_zero (by norm_num) hnt, ?_, ?_⟩
  · rw [div_pow, ← hnk (τ t)]
    field_simp
  · rw [div_pow]
    conv_rhs => rw [← hgt]
    simp only [g]
    have : n (τ t) ^ coverInProof_2 ≠ 0 := pow_ne_zero _ hnt
    field_simp

private lemma weierstrassCurveIdentity_22 (t : ℂ) :
    (weierstrassCurve_2 1728 t).c₄ = 1296 ∧ (weierstrassCurve_2 1728 t).c₆ = 46656 * t ∧
      (weierstrassCurve_2 0 t).c₄ = 1296 * t ∧ (weierstrassCurve_2 0 t).c₆ = 46656 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [weierstrassCurve_2, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;> norm_num <;> ring

theorem analyticAtEqExp (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) :
    ∃ τ μ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ AnalyticAt ℂ μ 0 ∧ τ 0 = expInProof_69 j₀ ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (τ t).im ∧ ModularFormCondition (weierstrassCurve_2 j₀ t).c₄ (weierstrassCurve_2 j₀ t).c₆
        (UpperHalfPlane.ofComplex (τ t)) (μ t) := by
  rcases hj with rfl | rfl
  ·
    set ρ : ℂ := cexp (2 * Real.pi * I / 3) with faInProof_2
    have hIsPrimitiveRootEqBy : IsPrimitiveRoot ρ 3 := by
      simpa [faInProof_2] using Complex.isPrimitiveRoot_exp 3 (by norm_num)
    have hρ : ρ ^ 2 + ρ + 1 = 0 := by
      have := hIsPrimitiveRootEqBy.geom_sum_eq_zero (by norm_num)
      simp [Finset.sum_range_succ] at this
      linear_combination this
    have hLe_69 : ρ ^ 3 = 1 := hIsPrimitiveRootEqBy.pow_eq_one
    have hIm : 0 < ρ.im := by
      have : (2 * Real.pi * I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by push_cast; ring
      rw [faInProof_2, this, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have algebraMapInProof_148 : ρ + 1 ≠ 0 := fun h ↦ by
      have h' : ρ = -1 := by linear_combination h
      rw [h'] at hρ
      norm_num at hρ
    have hR : corollariesInProof_18 0 (-1) 1 1 ρ = ρ := by
      rw [corollariesInProof_18, div_eq_iff (by push_cast; simpa using algebraMapInProof_148)]
      push_cast
      linear_combination -hρ
    have hprim : IsPrimitiveRoot (ρ ^ 2) 3 := hIsPrimitiveRootEqBy.pow_of_coprime 2 (by norm_num)
    have h4 : ModularForm.E₄ (UpperHalfPlane.ofComplex ρ) = 0 := by
      have h := upperHalfPlaneIdentity_5 (k := 4) ModularForm.E₄ (a := 0) (b := -1) (c := 1) (d := 1)
        (by norm_num) hIm
      rw [hR] at h
      have h' : (((1 : ℤ) : ℂ) * ρ + ((1 : ℤ) : ℂ)) ^ 4 = ρ ^ 2 := by
        push_cast
        rw [show 1 * ρ + 1 = -ρ ^ 2 by linear_combination hρ]
        linear_combination (ρ ^ 5 + ρ ^ 2) * hLe_69
      rw [h'] at h
      have : (1 - ρ ^ 2) * ModularForm.E₄ (UpperHalfPlane.ofComplex ρ) = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd (by linear_combination -h0) (hprim.ne_one (by norm_num))
      · exact h0
    have h6Impl : ModularForm.E₆ (UpperHalfPlane.ofComplex ρ) ≠ 0 := by
      intro h6Impl
      apply modularFormNeZero_5 ρ
      rw [h4, h6Impl]
      ring
    obtain ⟨τ, μ, valuationInProof_89, hABound_4, inlInProof_57, logHeightLeFinrank⟩ := analyticAtEqInstFintype ModularForm.E₆ ModularForm.E₄
      (by norm_num) hIm h6Impl h4 (derivNeZero_2 hIm h4)
    refine ⟨τ, μ, valuationInProof_89, hABound_4, by rw [inlInProof_57, expInProof_69]; simp [faInProof_2], ?_⟩
    filter_upwards [logHeightLeFinrank] with t ⟨ht, hμ, hValuationEqBy_14, hMulEqDivLeDivIff⟩
    obtain ⟨-, -, hc4Impl, hc6Impl⟩ := weierstrassCurveIdentity_22 t
    refine ⟨ht, hμ, ?_, ?_⟩
    · rw [hc4Impl, hMulEqDivLeDivIff]; norm_num
    · rw [hc6Impl, hValuationEqBy_14]; norm_num
  ·
    have hIm : (0 : ℝ) < I.im := by simp
    have hR : corollariesInProof_18 0 (-1) 1 0 I = I := by simp [corollariesInProof_18, Complex.div_I]
    have h6Impl : ModularForm.E₆ (UpperHalfPlane.ofComplex I) = 0 := by
      have h := upperHalfPlaneIdentity_5 (k := 6) ModularForm.E₆ (a := 0) (b := -1) (c := 1) (d := 0)
        (by norm_num) hIm
      rw [hR] at h
      have hPowIdentity_63 : (((1 : ℤ) : ℂ) * I + ((0 : ℤ) : ℂ)) ^ 6 = -1 := by
        push_cast
        rw [show (1 * I + 0) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
        norm_num
      rw [hPowIdentity_63] at h
      linear_combination h / 2
    have h4 : ModularForm.E₄ (UpperHalfPlane.ofComplex I) ≠ 0 := by
      intro h4
      apply modularFormNeZero_5 I
      rw [h4, h6Impl]
      ring
    obtain ⟨τ, μ, valuationInProof_89, hABound_4, inlInProof_57, logHeightLeFinrank⟩ := analyticAtEqInstFintype ModularForm.E₄ ModularForm.E₆
      (by norm_num) hIm h4 h6Impl (derivNeZero hIm h6Impl)
    refine ⟨τ, μ, valuationInProof_89, hABound_4, by rw [inlInProof_57, expInProof_69]; simp, ?_⟩
    filter_upwards [logHeightLeFinrank] with t ⟨ht, hμ, hMulEqDivLeDivIff, hValuationEqBy_14⟩
    obtain ⟨hc4Impl, hc6Impl, -, -⟩ := weierstrassCurveIdentity_22 t
    refine ⟨ht, hμ, ?_, ?_⟩
    · rw [hc4Impl, hMulEqDivLeDivIff]; norm_num
    · rw [hc6Impl, hValuationEqBy_14]; norm_num

end Corollaries
