module
public import P.SerreUniformityBounds.WeierstrassPFunction.CorollariesCondition2
public import P.SerreUniformityBounds.WeierstrassPFunction.AnalyticAtEqDeriv
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

@[expose] public section

namespace Corollaries

open PowerSeries Complex Filter Topology
open scoped MatrixGroups ModularForm

private noncomputable def modularFormInProof_5 (z : ℂ) : ℂ :=
  ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 - ModularForm.E₆ (UpperHalfPlane.ofComplex z) ^ 2

private lemma analyticAtUpperHalfPlane {k : ℤ} (f : ModularForm 𝒮ℒ k) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (fun w ↦ f (UpperHalfPlane.ofComplex w)) z :=
  DifferentiableOn.analyticAt (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f))
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)

private lemma upperHalfPlaneIdentity_3 {k : ℕ} (f : ModularForm 𝒮ℒ k) {a b c d : ℤ}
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

private lemma modularFormNeZero (z : ℂ) : modularFormInProof_5 z ≠ 0 := by
  intro h
  have := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (UpperHalfPlane.ofComplex z)
  rw [modularFormInProof_5] at h
  rw [h, zero_div] at this
  exact ModularForm.discriminant_ne_zero _ this

private lemma analyticAtModularForm {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ modularFormInProof_5 z :=
  ((analyticAtUpperHalfPlane ModularForm.E₄ hz).pow 3).sub
    ((analyticAtUpperHalfPlane ModularForm.E₆ hz).pow 2)

private lemma modularFormIdentity_5 {a b c d : ℤ} (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    modularFormInProof_5 (corollariesInProof_18 a b c d z) = (c * z + d) ^ 12 * modularFormInProof_5 z := by
  simp only [modularFormInProof_5]
  rw [upperHalfPlaneIdentity_3 (k := 4) ModularForm.E₄ h hz,
    upperHalfPlaneIdentity_3 (k := 6) ModularForm.E₆ h hz]
  ring

private lemma analyticAtIdentity_6 {h : ℂ → ℂ} {z₀ : ℂ} (hh : AnalyticAt ℂ h z₀) (h0 : h z₀ ≠ 0)
    {n : ℕ} (hn : n ≠ 0) : ∃ s : ℂ → ℂ, AnalyticAt ℂ s z₀ ∧ ∀ z, s z ^ n = h z := by
  refine ⟨fun z ↦ h z₀ ^ (n⁻¹ : ℂ) * (h z / h z₀) ^ (n⁻¹ : ℂ), ?_, fun z ↦ ?_⟩
  · refine analyticAt_const.mul ((hh.div analyticAt_const h0).cpow analyticAt_const ?_)
    simp only [Pi.div_apply, div_self h0]
    exact Complex.one_mem_slitPlane
  · rw [mul_pow, Complex.cpow_nat_inv_pow _ hn, Complex.cpow_nat_inv_pow _ hn]
    field_simp

private lemma subsetPolynomialEq {q : ℂ → ℂ} {z₀ : ℂ} (hq : ContinuousAt q z₀) {n : ℕ}
    (hn : n ≠ 0) (h1 : ∀ᶠ z in 𝓝 z₀, q z ^ n = 1) : ∀ᶠ z in 𝓝 z₀, q z = q z₀ := by
  have hfin : ({x : ℂ | x ^ n = 1} \ {q z₀}).Finite := by
    refine Set.Finite.subset (Polynomial.nthRoots n (1 : ℂ)).toFinset.finite_toSet ?_
    intro x hx
    simpa [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)] using hx.1
  have hopen : IsOpen ({x : ℂ | x ^ n = 1} \ {q z₀})ᶜ := hfin.isClosed.isOpen_compl
  have hmem : q z₀ ∈ ({x : ℂ | x ^ n = 1} \ {q z₀})ᶜ := by simp
  filter_upwards [hq.preimage_mem_nhds (hopen.mem_nhds hmem), h1] with z hz hz1Impl
  by_contra hNeInProof
  exact hz ⟨hz1Impl, hNeInProof⟩

private lemma analyticAtInProof_31 {a b c d : ℤ} {τ : ℂ} (h : (c : ℂ) * τ + d ≠ 0) :
    AnalyticAt ℂ (corollariesInProof_18 a b c d) τ := by
  unfold corollariesInProof_18
  fun_prop (disch := exact h)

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
  apply modularFormNeZero z
  rw [modularFormInProof_5, hz', h4, h]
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
  apply modularFormNeZero z
  rw [modularFormInProof_5, hz', h6Impl, h]
  ring

private lemma analyticAtEqDeriv_2 {k e : ℕ} (f : ModularForm 𝒮ℒ k) (he : e ≠ 0)
    (castHomIdentity : k * e = 12) {τ₀ : ℂ} {d₀ : ℤ} (isSymmInProof_32 : 0 < τ₀.im)
    (hR : corollariesInProof_18 0 (-1) 1 d₀ τ₀ = τ₀) (rEqZero : f (UpperHalfPlane.ofComplex τ₀) = 0)
    (hf1 : deriv (fun w ↦ f (UpperHalfPlane.ofComplex w)) τ₀ ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g τ₀ ∧ g τ₀ = 0 ∧ deriv g τ₀ ≠ 0 ∧
      (∀ᶠ τ in 𝓝 τ₀, g (corollariesInProof_18 0 (-1) 1 d₀ τ) = (τ₀ + d₀) ^ k * g τ) ∧
      ∀ τ, g τ ^ e = 1728 * f (UpperHalfPlane.ofComplex τ) ^ e / modularFormInProof_5 τ := by
  have hF : AnalyticAt ℂ (fun w ↦ f (UpperHalfPlane.ofComplex w)) τ₀ :=
    analyticAtUpperHalfPlane f isSymmInProof_32
  have hH := analyticAtModularForm isSymmInProof_32
  obtain ⟨s, hs, hsn⟩ := analyticAtIdentity_6 (h := fun z ↦ 1728 / modularFormInProof_5 z)
    (analyticAt_const.div hH (modularFormNeZero τ₀))
    (div_ne_zero (by norm_num) (modularFormNeZero τ₀)) he
  have hs0 : ∀ z, s z ≠ 0 := fun z h0 ↦ by
    have := hsn z
    rw [h0, zero_pow he] at this
    exact div_ne_zero (by norm_num) (modularFormNeZero z) this.symm
  have hden : τ₀ + d₀ ≠ 0 := by
    intro h0
    have : corollariesInProof_18 0 (-1) 1 d₀ τ₀ = 0 := by simp [corollariesInProof_18, h0]
    rw [hR] at this
    rw [this] at isSymmInProof_32
    simp at isSymmInProof_32
  have hAnalyticAtIdentity_3 : AnalyticAt ℂ (corollariesInProof_18 0 (-1) 1 d₀) τ₀ := analyticAtInProof_31 (by simpa using hden)
  refine ⟨fun z ↦ f (UpperHalfPlane.ofComplex z) * s z, hF.mul hs, by simp [rEqZero], ?_, ?_, ?_⟩
  · have hd : HasDerivAt (fun z ↦ f (UpperHalfPlane.ofComplex z) * s z)
        (deriv (fun w ↦ f (UpperHalfPlane.ofComplex w)) τ₀ * s τ₀ +
          f (UpperHalfPlane.ofComplex τ₀) * deriv s τ₀) τ₀ :=
      hF.differentiableAt.hasDerivAt.mul hs.differentiableAt.hasDerivAt
    rw [hd.deriv, rEqZero, zero_mul, add_zero]
    exact mul_ne_zero hf1 (hs0 τ₀)
  · have houseCoeff : ContinuousAt (corollariesInProof_18 0 (-1) 1 d₀) τ₀ := hAnalyticAtIdentity_3.continuousAt
    have himImpl : ∀ᶠ τ in 𝓝 τ₀, 0 < τ.im := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds isSymmInProof_32
    have hcont : ContinuousAt (fun τ : ℂ ↦ τ + (d₀ : ℂ)) τ₀ := by fun_prop
    have hNeInProof : ∀ᶠ τ in 𝓝 τ₀, τ + (d₀ : ℂ) ≠ 0 := hcont.eventually_ne hden
    let q : ℂ → ℂ := fun τ ↦ s (corollariesInProof_18 0 (-1) 1 d₀ τ) * (τ + (d₀ : ℂ)) ^ k / s τ
    have hqc : ContinuousAt q τ₀ :=
      ((hs.continuousAt.comp_of_eq houseCoeff hR).mul (hcont.pow k)).div hs.continuousAt (hs0 τ₀)
    have hq1Impl : ∀ᶠ τ in 𝓝 τ₀, q τ ^ e = 1 := by
      filter_upwards [himImpl, hNeInProof] with τ hτ valuationInProof_91
      simp only [q]
      rw [div_pow, mul_pow, hsn, hsn, ← pow_mul, castHomIdentity, modularFormIdentity_5 (by norm_num) hτ]
      have h1 := modularFormNeZero τ
      push_cast
      field_simp
    have hq0Impl : q τ₀ = (τ₀ + d₀) ^ k := by
      simp only [q, hR]
      rw [mul_div_cancel_left₀ _ (hs0 τ₀)]
    filter_upwards [subsetPolynomialEq hqc he hq1Impl, himImpl] with τ hq hτ
    rw [hq0Impl] at hq
    simp only [q] at hq
    rw [div_eq_iff (hs0 τ)] at hq
    rw [upperHalfPlaneIdentity_3 f (by norm_num) hτ]
    push_cast
    linear_combination f (UpperHalfPlane.ofComplex τ) * hq
  · intro τ
    simp only
    rw [mul_pow, hsn]
    ring

private noncomputable def cexpInProof_16 : ℂ := cexp (2 * Real.pi * I / 3)

private lemma isPrimitiveRootCexp : IsPrimitiveRoot cexpInProof_16 3 := by
  simpa [cexpInProof_16] using Complex.isPrimitiveRoot_exp 3 (by norm_num)

private lemma cexpEqZero_2 : cexpInProof_16 ^ 2 + cexpInProof_16 + 1 = 0 := by
  have := isPrimitiveRootCexp.geom_sum_eq_zero (by norm_num)
  simp [Finset.sum_range_succ] at this
  linear_combination this

private lemma cexpPos : 0 < cexpInProof_16.im := by
  have : (2 * Real.pi * I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by push_cast; ring
  rw [cexpInProof_16, this, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private lemma isPrimitiveRootEqDeriv {τ₀ : ℂ}
    (h : τ₀ = I ∨ τ₀ = cexp (2 * Real.pi * I / 3)) :
    ∃ (g : ℂ → ℂ) (ζ : ℂ) (e : ℕ) (d₀ : ℤ), 0 < e ∧ IsPrimitiveRoot ζ e ∧
      AnalyticAt ℂ g τ₀ ∧ g τ₀ = 0 ∧ deriv g τ₀ ≠ 0 ∧ corollariesInProof_18 0 (-1) 1 d₀ τ₀ = τ₀ ∧
      (∀ᶠ τ in 𝓝 τ₀, g (corollariesInProof_18 0 (-1) 1 d₀ τ) = ζ * g τ) ∧
      ∀ᶠ τ in 𝓝 τ₀, modularFormUpperHalfPlane τ = modularFormUpperHalfPlane τ₀ + g τ ^ e := by
  rcases h with rfl | h
  · have hIm : (0 : ℝ) < I.im := by simp
    have hR : corollariesInProof_18 0 (-1) 1 0 I   = I := by simp [corollariesInProof_18, Complex.div_I]
    have h6Impl : ModularForm.E₆ (UpperHalfPlane.ofComplex I) = 0 := by
      have h := upperHalfPlaneIdentity_3              (k := 6) ModularForm.E₆ (a := 0) (b := -1) (c := 1) (d := 0)
        (by norm_num) hIm
      rw [hR] at h
      have hPowIdentity_63 : (((1 : ℤ) : ℂ) * I + ((0 : ℤ) : ℂ)) ^ 6 = -1 := by
        push_cast
        rw [show (1 * I + 0) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
        norm_num
      rw [hPowIdentity_63] at h
      linear_combination h / 2
    obtain ⟨g, hg, hg0, hg1, hMulBound_24, hgjImpl⟩ := analyticAtEqDeriv_2 (k := 6) (e := 2)
      ModularForm.E₆ (by norm_num) (by norm_num) hIm hR h6Impl (derivNeZero hIm h6Impl)
    have hJImpl : ∀ τ, modularFormUpperHalfPlane τ = 1728 + g τ ^ 2 := by
      intro τ
      rw [hgjImpl τ, modularFormUpperHalfPlane]
      have h0 := modularFormNeZero τ
      simp only [modularFormInProof_5] at h0 ⊢
      field_simp
      ring
    refine ⟨g, -1, 2, 0, by norm_num, IsPrimitiveRoot.neg_one 0 (by norm_num), hg, hg0, hg1, hR,
      ?_, ?_⟩
    · filter_upwards [hMulBound_24] with τ h
      rw [h]
      congr 1
      push_cast
      rw [show (I + 0) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
      norm_num
    · filter_upwards with τ
      rw [hJImpl τ, hJImpl I, hg0]
      ring
  · set ρ : ℂ := cexpInProof_16 with faInProof_2
    have hOfComplex : τ₀ = ρ := h
    subst hOfComplex
    have hρ : ρ ^ 2 + ρ + 1 = 0 := cexpEqZero_2
    have hLe_69 : ρ ^ 3 = 1 := isPrimitiveRootCexp.pow_eq_one
    have hIm : 0 < ρ.im := cexpPos
    have algebraMapInProof_148 : ρ + 1 ≠ 0 := fun h ↦ by
      have h' : ρ = -1 := by linear_combination h
      rw [h'] at hρ
      norm_num at hρ
    have hR : corollariesInProof_18 0 (-1) 1 1 ρ = ρ := by
      rw [corollariesInProof_18, div_eq_iff (by push_cast; simpa using algebraMapInProof_148)]
      push_cast
      linear_combination -hρ
    have hζ : (ρ + ((1 : ℤ) : ℂ)) ^ 4 = ρ ^ 2 := by
      push_cast
      rw [show ρ + 1 = -ρ ^ 2 by linear_combination hρ]
      linear_combination (ρ ^ 5 + ρ ^ 2) * hLe_69
    have hprim : IsPrimitiveRoot (ρ ^ 2) 3 :=
      isPrimitiveRootCexp.pow_of_coprime 2 (by norm_num)
    have h4 : ModularForm.E₄ (UpperHalfPlane.ofComplex ρ) = 0 := by
      have h := upperHalfPlaneIdentity_3 (k := 4) ModularForm.E₄ (a := 0) (b := -1) (c := 1) (d := 1)
        (by norm_num) hIm
      rw [hR] at h
      have h' : (((1 : ℤ) : ℂ) * ρ + ((1 : ℤ) : ℂ)) ^ 4 = ρ ^ 2 := by rw [← hζ]; push_cast; ring
      rw [h'] at h
      have : (1 - ρ ^ 2) * ModularForm.E₄ (UpperHalfPlane.ofComplex ρ) = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd (by linear_combination -h0) (hprim.ne_one (by norm_num))
      · exact h0
    obtain ⟨g, hg, hg0, hg1, hMulBound_24, hgjImpl⟩ := analyticAtEqDeriv_2 (k := 4) (e := 3)
      ModularForm.E₄ (by norm_num) (by norm_num) hIm hR h4 (derivNeZero_2 hIm h4)
    have hJImpl : ∀ τ, modularFormUpperHalfPlane τ = g τ ^ 3 := by
      intro τ
      rw [hgjImpl τ, modularFormUpperHalfPlane]
      simp only [modularFormInProof_5]
    refine ⟨g, ρ ^ 2, 3, 1, by norm_num, hprim, hg, hg0, hg1, hR, ?_, ?_⟩
    · filter_upwards [hMulBound_24] with τ h
      rw [h, hζ]
    · filter_upwards with τ
      rw [hJImpl τ, hJImpl ρ, hg0]
      ring

private lemma conjNeZero {a b c d : ℤ} (hdetImpl : 0 < a * d - b * c) {τ : ℂ} (hτ : 0 < τ.im) :
    (c : ℂ) * τ + d ≠ 0 := by
  intro h
  have himImpl : (c : ℝ) * τ.im = 0 := by simpa using congrArg Complex.im h
  have hc : c = 0 := by exact_mod_cast (mul_eq_zero.mp himImpl).resolve_right hτ.ne'
  subst hc
  have hd : d = 0 := by simpa using h
  subst hd
  simp at hdetImpl

private lemma addIdentity_1178 {a b c d a' b' c' d' : ℤ} {τ : ℂ} (h1 : (c' : ℂ) * τ + d' ≠ 0) :
    corollariesInProof_18 a b c d (corollariesInProof_18 a' b' c' d' τ) =
      corollariesInProof_18 (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') τ := by
  simp only [corollariesInProof_18]
  push_cast
  have e1 : (a : ℂ) * ((a' * τ + b') / (c' * τ + d')) + b =
      ((a * a' + b * c') * τ + (a * b' + b * d')) / (c' * τ + d') := by
    rw [eq_div_iff h1, add_mul, mul_assoc, div_mul_cancel₀ _ h1]
    ring
  have e2 : (c : ℂ) * ((a' * τ + b') / (c' * τ + d')) + d =
      ((c * a' + d * c') * τ + (c * b' + d * d')) / (c' * τ + d') := by
    rw [eq_div_iff h1, add_mul, mul_assoc, div_mul_cancel₀ _ h1]
    ring
  rw [e1, e2, div_div_div_cancel_right₀ h1]

private lemma powEqZero_15 {a b c d : ℤ} {τ : ℂ} (h : (c : ℂ) * τ + d ≠ 0)
    (hfix : corollariesInProof_18 a b c d τ = τ) : (c : ℂ) * τ ^ 2 + (d - a) * τ - b = 0 := by
  rw [corollariesInProof_18, div_eq_iff h] at hfix
  linear_combination -hfix

private lemma xIdentity_161 {x y : ℤ} {τ : ℂ} (hτ : τ.im ≠ 0) (h : (x : ℂ) * τ - y = 0) :
    x = 0 ∧ y = 0 := by
  have himImpl : (x : ℝ) * τ.im = 0 := by simpa using congrArg Complex.im h
  have hx : x = 0 := by exact_mod_cast (mul_eq_zero.mp himImpl).resolve_right hτ
  subst hx
  refine ⟨rfl, ?_⟩
  have : ((y : ℤ) : ℂ) = 0 := by simpa using h
  exact_mod_cast this

private lemma mulIdentity_1228 {a b c d a' b' c' d' : ℤ} {τ : ℂ} (hτ : τ.im ≠ 0)
    (h : (c : ℂ) * τ ^ 2 + (d - a) * τ - b = 0)
    (h' : (c' : ℂ) * τ ^ 2 + (d' - a') * τ - b' = 0) :
    b * c' = b' * c ∧ c' * (d - a) = c * (d' - a') ∧ b' * (d - a) = b * (d' - a') := by
  obtain ⟨hx, hy⟩ := xIdentity_161 (x := c' * (d - a) - c * (d' - a')) (y := c' * b - c * b')
    hτ (by push_cast; linear_combination c' * h - c * h')
  have hx' : ((c' * (d - a) - c * (d' - a') : ℤ) : ℂ) = 0 := by exact_mod_cast hx
  push_cast at hx'
  have hz : ((b' * (d - a) - b * (d' - a') : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (d' - a') * h - (d - a) * h' + τ ^ 2 * hx'
  have hz' : b' * (d - a) - b * (d' - a') = 0 := by exact_mod_cast hz
  refine ⟨by linear_combination hy, by linear_combination hx, by linear_combination hz'⟩

private lemma mulIdentityNeEq {a b c d d₀ : ℤ} {τ₀ : ℂ} (isSymmInProof_32 : 0 < τ₀.im)
    (hdetImpl : 0 < a * d - b * c) (hfix : corollariesInProof_18 a b c d τ₀ = τ₀)
    (hR : corollariesInProof_18 0 (-1) 1 d₀ τ₀ = τ₀) :
    ∀ᶠ τ in 𝓝 τ₀, corollariesInProof_18 0 (-1) 1 d₀ (corollariesInProof_18 a b c d τ) =
      corollariesInProof_18 a b c d (corollariesInProof_18 0 (-1) 1 d₀ τ) := by
  have hR1 : (0 : ℤ) < 0 * d₀ - (-1) * 1 := by norm_num
  have e1 := powEqZero_15 (conjNeZero hdetImpl isSymmInProof_32) hfix
  have e2 := powEqZero_15 (conjNeZero hR1 isSymmInProof_32) hR
  obtain ⟨k1Impl, k2Impl, k3⟩ := mulIdentity_1228 isSymmInProof_32.ne' e1 e2
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds isSymmInProof_32] with τ hτ
  have hτ' : 0 < τ.im := hτ
  rw [addIdentity_1178 (conjNeZero hdetImpl hτ'), addIdentity_1178 (conjNeZero hR1 hτ')]
  congr 1 <;> first | linear_combination k1Impl | linear_combination -k1Impl | linear_combination k3 |
    linear_combination -k2Impl

theorem analyticAtAnalyticAt_2 : ExpAnalyticAtCondition := by
  intro j₀ τ₀ a b c d _ isSymmInProof_32 hptImpl hGermIdentity hdetImpl hfix
  obtain ⟨g, ζ, e, d₀, he, hζ, hg, hg0, hg1, hR, hMulBound_24, hOrderEqBy⟩ := isPrimitiveRootEqDeriv hptImpl
  have hR1 : (0 : ℤ) < 0 * d₀ - (-1) * 1 := by norm_num
  have hCoeffInProof_18 : AnalyticAt ℂ (corollariesInProof_18 a b c d) τ₀ := analyticAtInProof_31 (conjNeZero hdetImpl isSymmInProof_32)
  have hAnalyticAtIdentity_3 : AnalyticAt ℂ (corollariesInProof_18 0 (-1) 1 d₀) τ₀ :=
    analyticAtInProof_31 (conjNeZero hR1 isSymmInProof_32)
  obtain ⟨ψ, hψ, finsuppSingle_54, -, hrel⟩ := analyticAtEqDeriv he hζ hg hg0 hg1 hAnalyticAtIdentity_3 hR hCoeffInProof_18 hfix
    hMulBound_24 (mulIdentityNeEq isSymmInProof_32 hdetImpl hfix hR)
  have flipCondition_12 : Tendsto (corollariesInProof_18 a b c d) (𝓝 τ₀) (𝓝 τ₀) := by
    have h1 := hCoeffInProof_18.continuousAt.tendsto
    rwa [hfix] at h1
  refine ⟨ψ, hψ, finsuppSingle_54, ?_, ?_⟩
  · filter_upwards [hrel, hOrderEqBy, flipCondition_12.eventually hOrderEqBy] with τ h1 h2 h3
    rw [h3, h2, hGermIdentity, add_sub_cancel_left, h1]
  · filter_upwards [hg.differentiableAt.hasDerivAt.eventually_ne (c := 0) hg1,
      nhdsWithin_le_nhds hOrderEqBy] with τ h1 h2
    rw [h2, hGermIdentity]
    intro h
    exact h1 (pow_eq_zero_iff he.ne' |>.mp (by linear_combination h))

end Corollaries
