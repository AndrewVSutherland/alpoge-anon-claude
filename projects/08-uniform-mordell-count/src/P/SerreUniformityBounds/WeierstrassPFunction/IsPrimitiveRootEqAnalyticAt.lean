module
public import P.SerreUniformityBounds.WeierstrassPFunction.FoundationsLemmas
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

private lemma hasDerivAtInProof_13 {a b c d : ℤ} {τ : ℂ} (h : (c : ℂ) * τ + d ≠ 0) :
    HasDerivAt (corollariesInProof_18 a b c d) ((a * d - b * c) / ((c : ℂ) * τ + d) ^ 2) τ := by
  have h1 : HasDerivAt (fun τ : ℂ ↦ (a : ℂ) * τ + b) a τ := by
    simpa using ((hasDerivAt_id τ).const_mul (a : ℂ)).add_const (b : ℂ)
  have h2 : HasDerivAt (fun τ : ℂ ↦ (c : ℂ) * τ + d) c τ := by
    simpa using ((hasDerivAt_id τ).const_mul (c : ℂ)).add_const (d : ℂ)
  convert h1.div h2 h using 1
  · funext x
    simp [corollariesInProof_18]
  · ring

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

private lemma addNeZero_24 {c d z₀ : ℂ} (h : c * z₀ + d ≠ 0) :
    ∀ᶠ z in 𝓝 z₀, c * z + d ≠ 0 :=
  (by fun_prop : ContinuousAt (fun z : ℂ ↦ c * z + d) z₀).eventually_ne h

theorem isPrimitiveRootEqAnalyticAt {p : ℕ} {j₀ : ℤ} {u : ℂ} (hp : p.Prime)
    (hu : CorollariesCondition_14 p j₀ u) :
    ∃ (g R : ℂ → ℂ) (τ₀ ζ : ℂ) (e : ℕ) (a b c d : ℤ), 0 < e ∧ IsPrimitiveRoot ζ e ∧
      0 < τ₀.im ∧ a * d - b * c = p ∧ AnalyticAt ℂ g τ₀ ∧ g τ₀ = 0 ∧ deriv g τ₀ ≠ 0 ∧
      AnalyticAt ℂ R τ₀ ∧ R τ₀ = τ₀ ∧ corollariesInProof_18 a b c d τ₀ = τ₀ ∧
      deriv (corollariesInProof_18 a b c d) τ₀ ^ e = u ∧ (∀ᶠ τ in 𝓝 τ₀, g (R τ) = ζ * g τ) ∧
      (∀ᶠ τ in 𝓝 τ₀, R (corollariesInProof_18 a b c d τ) = corollariesInProof_18 a b c d (R τ)) ∧
      ∀ᶠ τ in 𝓝 τ₀, modularFormUpperHalfPlane τ = j₀ + g τ ^ e := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨a, b, θ, ⟨rfl, hθ, hab, hu⟩ | ⟨rfl, hθ, hab, hu⟩⟩ := hu
  · obtain ⟨β, hβ, hBBound_7⟩ : ∃ β : ℤ, (β : ℂ) * I = b * θ ∧ β ^ 2 = b ^ 2 := by
      have h : (θ - I) * (θ + I) = 0 := by linear_combination hθ - I_sq
      rcases mul_eq_zero.mp h with h | h
      · exact ⟨b, by rw [sub_eq_zero.mp h], rfl⟩
      · exact ⟨-b, by rw [eq_neg_of_add_eq_zero_left h]; push_cast; ring, by ring⟩
    rw [← hβ] at hu
    have hdetImpl : a * a - β * (-β) = (p : ℤ) := by linear_combination hab + hBBound_7
    set D : ℂ := ((-β : ℤ) : ℂ) * I + (a : ℤ) with discrInProof_5
    have hAddIdentity_320 : (p : ℂ) = (a + β * I) * D := by
      have : ((a * a - β * (-β) : ℤ) : ℂ) = p := by exact_mod_cast hdetImpl
      push_cast at this
      rw [discrInProof_5]
      push_cast
      linear_combination -this + (β : ℂ) ^ 2 * I_sq
    have hP : (a : ℂ) + β * I ≠ 0 := fun h ↦ hp0 (by rw [hAddIdentity_320, h, zero_mul])
    have hD : D ≠ 0 := fun h ↦ hp0 (by rw [hAddIdentity_320, h, mul_zero])
    rw [hAddIdentity_320] at hu
    have hCoeffEqMulValInv : u * D ^ 2 = ((a : ℂ) + β * I) ^ 2 :=
      mul_left_cancel₀ (pow_ne_zero 2 hP) (by linear_combination hu)
    have hIm : (0 : ℝ) < I.im := by simp
    have hR : corollariesInProof_18 0 (-1) 1 0 I = I := by simp [corollariesInProof_18, Complex.div_I]
    have h6Impl : ModularForm.E₆ (UpperHalfPlane.ofComplex I) = 0 := by
      have h := upperHalfPlaneIdentity_3 (k := 6) ModularForm.E₆ (a := 0) (b := -1) (c := 1) (d := 0)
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
    have valuationSubringInProof_116 : ((-β : ℤ) : ℂ) * I + (a : ℤ) ≠ 0 := hD
    have hAI : (a : ℂ) * I + β ≠ 0 := by
      rw [show (a : ℂ) * I + β = I * D by rw [discrInProof_5]; push_cast; linear_combination (β : ℂ) * I_sq]
      exact mul_ne_zero I_ne_zero hD
    refine ⟨g, corollariesInProof_18 0 (-1) 1 0, I, -1, 2, a, β, -β, a, by norm_num,
      IsPrimitiveRoot.neg_one 0 (by norm_num), hIm, hdetImpl, hg, hg0, hg1,
      analyticAtInProof_31 (by simp), hR, ?_, ?_, ?_, ?_, ?_⟩
    · rw [corollariesInProof_18, div_eq_iff valuationSubringInProof_116]
      push_cast
      linear_combination (β : ℂ) * I_sq
    · rw [(hasDerivAtInProof_13 valuationSubringInProof_116).deriv]
      have hN : ((a : ℤ) : ℂ) * ((a : ℤ) : ℂ) - ((β : ℤ) : ℂ) * ((-β : ℤ) : ℂ) = p := by
        exact_mod_cast hdetImpl
      rw [hN, ← discrInProof_5, hAddIdentity_320, show (a + β * I) * D / D ^ 2 = (a + β * I) / D by field_simp,
        div_pow, div_eq_iff (pow_ne_zero 2 hD)]
      linear_combination -hCoeffEqMulValInv
    · filter_upwards [hMulBound_24] with τ h
      rw [h]
      congr 1
      push_cast
      rw [show (I + 0) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
      norm_num
    · have h1 : ∀ᶠ τ in 𝓝 I, τ ≠ 0 := continuousAt_id.eventually_ne I_ne_zero
      have h2 : ∀ᶠ τ in 𝓝 I, ((-β : ℤ) : ℂ) * τ + (a : ℤ) ≠ 0 := addNeZero_24 valuationSubringInProof_116
      have h3 : ∀ᶠ τ in 𝓝 I, (a : ℂ) * τ + β ≠ 0 := addNeZero_24 hAI
      filter_upwards [h1, h2, h3] with τ h1 h2 h3
      push_cast at h2 ⊢
      have h3Impl : (β : ℂ) + a * τ ≠ 0 := by rw [add_comm]; exact h3
      have h2' : (a : ℂ) - τ * β ≠ 0 := fun h ↦ by
        apply h2
        linear_combination h
      have h4 : (a : ℂ) + β * τ⁻¹ ≠ 0 := by
        rw [show (a : ℂ) + β * τ⁻¹ = (a * τ + β) / τ by field_simp]
        exact div_ne_zero h3 h1
      have key : ((0 : ℂ) * ((a * τ + β) / (-β * τ + a)) + -1) /
            (1 * ((a * τ + β) / (-β * τ + a)) + 0) =
          (a * (-1 / τ) + β) / (-β * (-1 / τ) + a) := by
        have hm0 : ((a : ℂ) * τ + β) / (-β * τ + a) ≠ 0 := div_ne_zero h3 h2
        rw [show (a : ℂ) * (-1 / τ) + β = (β * τ - a) / τ by field_simp; ring,
          show -(β : ℂ) * (-1 / τ) + a = (a * τ + β) / τ by field_simp; ring,
          div_div_div_cancel_right₀ h1, zero_mul, zero_add, one_mul, add_zero,
          div_eq_div_iff hm0 h3, mul_div_assoc', eq_div_iff h2]
        ring
      simp only [corollariesInProof_18]
      push_cast
      simpa using key
    · filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hIm] with τ hτ
      rw [hgjImpl τ, modularFormUpperHalfPlane]
      have h0 := modularFormNeZero τ
      simp only [modularFormInProof_5] at h0 ⊢
      push_cast
      field_simp
      ring
  · set ρ : ℂ := cexpInProof_16 with faInProof_2
    have hρ : ρ ^ 2 + ρ + 1 = 0 := cexpEqZero_2
    have hLe_69 : ρ ^ 3 = 1 := isPrimitiveRootCexp.pow_eq_one
    have hIm : 0 < ρ.im := cexpPos
    obtain ⟨x, y, hxy, hdetImpl⟩ : ∃ x y : ℤ, (x : ℂ) - y * ρ = a + b * θ ∧
        x * (x + y) - (-y) * y = (p : ℤ) := by
      have h : (θ - ρ) * (θ + 1 + ρ) = 0 := by linear_combination hθ - hρ
      rcases mul_eq_zero.mp h with h | h
      · exact ⟨a, -b, by rw [sub_eq_zero.mp h]; push_cast; ring, by linear_combination hab⟩
      · exact ⟨a - b, b, by rw [show θ = -1 - ρ by linear_combination h]; push_cast; ring,
          by linear_combination hab⟩
    rw [← hxy] at hu
    set α : ℂ := ((y : ℤ) : ℂ) * ρ + ((x + y : ℤ) : ℂ) with intermediateFieldAdjoin_62
    have hMulIdentity_348 : (p : ℂ) = α * (x - y * ρ) := by
      have : ((x * (x + y) - (-y) * y : ℤ) : ℂ) = p := by exact_mod_cast hdetImpl
      push_cast at this
      rw [intermediateFieldAdjoin_62]
      push_cast
      linear_combination -this + (y : ℂ) ^ 2 * hρ
    have hP : (x : ℂ) - y * ρ ≠ 0 := fun h ↦ hp0 (by rw [hMulIdentity_348, h, mul_zero])
    have hα : α ≠ 0 := fun h ↦ hp0 (by rw [hMulIdentity_348, h, zero_mul])
    rw [hMulIdentity_348] at hu
    have hAlgebraMapIdentity_152 : u * α ^ 3 = ((x : ℂ) - y * ρ) ^ 3 :=
      mul_left_cancel₀ (pow_ne_zero 3 hP) (by linear_combination hu)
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
    have hSubringIdentityNeLtOfLeOfLt : ((y : ℤ) : ℂ) * ρ + ((x + y : ℤ) : ℂ) ≠ 0 := hα
    have hB : ((x + y : ℤ) : ℂ) * ρ + (x : ℤ) ≠ 0 := by
      rw [show ((x + y : ℤ) : ℂ) * ρ + (x : ℤ) = α * (ρ + 1) by
        rw [intermediateFieldAdjoin_62]; push_cast; linear_combination (-(y : ℂ)) * hρ]
      exact mul_ne_zero hα algebraMapInProof_148
    refine ⟨g, corollariesInProof_18 0 (-1) 1 1, ρ, ρ ^ 2, 3, x, -y, y, x + y, by norm_num, hprim, hIm, hdetImpl,
      hg, hg0, hg1, analyticAtInProof_31 (by push_cast; simpa using algebraMapInProof_148), hR, ?_, ?_, ?_, ?_, ?_⟩
    · rw [corollariesInProof_18, div_eq_iff hSubringIdentityNeLtOfLeOfLt]
      push_cast
      linear_combination (-(y : ℂ)) * hρ
    · rw [(hasDerivAtInProof_13 hSubringIdentityNeLtOfLeOfLt).deriv]
      have hN : ((x : ℤ) : ℂ) * ((x + y : ℤ) : ℂ) - ((-y : ℤ) : ℂ) * ((y : ℤ) : ℂ) = p := by
        exact_mod_cast hdetImpl
      rw [hN, ← intermediateFieldAdjoin_62, hMulIdentity_348,
        show α * ((x : ℂ) - y * ρ) / α ^ 2 = ((x : ℂ) - y * ρ) / α by field_simp, div_pow,
        div_eq_iff (pow_ne_zero 3 hα)]
      linear_combination -hAlgebraMapIdentity_152
    · filter_upwards [hMulBound_24] with τ h
      rw [h, hζ]
    · have h1 : ∀ᶠ τ in 𝓝 ρ, (1 : ℂ) * τ + 1 ≠ 0 := addNeZero_24 (by simpa using algebraMapInProof_148)
      have h2 : ∀ᶠ τ in 𝓝 ρ, ((y : ℤ) : ℂ) * τ + ((x + y : ℤ) : ℂ) ≠ 0 := addNeZero_24 hSubringIdentityNeLtOfLeOfLt
      have h3 : ∀ᶠ τ in 𝓝 ρ, ((x + y : ℤ) : ℂ) * τ + (x : ℤ) ≠ 0 := addNeZero_24 hB
      filter_upwards [h1, h2, h3] with τ h1 h2 h3
      rw [one_mul] at h1
      push_cast at h2 h3
      have key : ((0 : ℂ) * ((x * τ + -y) / (y * τ + (x + y))) + -1) /
            (1 * ((x * τ + -y) / (y * τ + (x + y))) + 1) =
          (x * (-1 / (τ + 1)) + -y) / (y * (-1 / (τ + 1)) + (x + y)) := by
        rw [show (x : ℂ) * (-1 / (τ + 1)) + -y = -(y * τ + (x + y)) / (τ + 1) by field_simp; ring,
          show (y : ℂ) * (-1 / (τ + 1)) + (x + y) = ((x + y) * τ + x) / (τ + 1) by
            field_simp; ring,
          div_div_div_cancel_right₀ h1, zero_mul, zero_add, one_mul, div_add_one h2,
          show (x : ℂ) * τ + -y + (y * τ + (x + y)) = (x + y) * τ + x by ring,
          div_div_eq_mul_div]
        ring
      simp only [corollariesInProof_18]
      push_cast
      simpa using key
    · filter_upwards with τ
      rw [hgjImpl τ, modularFormUpperHalfPlane]
      simp only [modularFormInProof_5]
      push_cast
      ring

end Corollaries
