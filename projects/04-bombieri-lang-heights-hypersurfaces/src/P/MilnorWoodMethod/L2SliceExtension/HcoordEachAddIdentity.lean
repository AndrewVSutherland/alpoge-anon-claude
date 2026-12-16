import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

namespace hcoordEachAddIdentity

open MeasureTheory Filter Topology Set Complex
open scoped ContDiff ComplexConjugate
open Hyperbolic (Space fderivInProof endInProof_2 fderivInProof_2 tendstoGtAtTop_3 ContDiffHasCompactSupportCondition)

variable {n : ℕ}

theorem coeffIdentity_3 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Space n → F} {y : Space n}
    (h : ContDiffAt ℝ 2 f y) :
    (∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z) ∧ DifferentiableAt ℝ (fderiv ℝ f) y := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h.eventually (by simp)] with z hz
    exact hz.differentiableAt (by simp)
  · exact (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)

theorem unfoldFderivEq {f g : Space n → ℝ} {y : Space n} (h : f =ᶠ[𝓝 y] g) (v : Space n) :
    fderivInProof f y v = fderivInProof g y v := by
  unfold Hyperbolic.fderivInProof
  rw [h.fderiv.fderiv_eq]

theorem addIdentity_29 {f g : Space n → ℝ} {y : Space n} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v : Space n) :
    fderivInProof (fun z => f z + g z) y v = fderivInProof f y v + fderivInProof g y v := by
  obtain ⟨hf1, hf2⟩ := coeffIdentity_3 hf
  obtain ⟨hg1, hg2⟩ := coeffIdentity_3 hg
  have e : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ g z := by
    filter_upwards [hf1, hg1] with z a b
    exact (a.hasFDerivAt.add b.hasFDerivAt).fderiv
  unfold Hyperbolic.fderivInProof
  rw [e.fderiv_eq, (show HasFDerivAt (fun z => fderiv ℝ f z + fderiv ℝ g z) _ y from
    hf2.hasFDerivAt.add hg2.hasFDerivAt).fderiv]
  simp only [add_apply]
  ring

theorem fderivIdentity_7 {f g : Space n → ℝ} {y : Space n} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v : Space n) :
    fderivInProof (fun z => f z - g z) y v = fderivInProof f y v - fderivInProof g y v := by
  obtain ⟨hf1, hf2⟩ := coeffIdentity_3 hf
  obtain ⟨hg1, hg2⟩ := coeffIdentity_3 hg
  have e : fderiv ℝ (fun z => f z - g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z - fderiv ℝ g z := by
    filter_upwards [hf1, hg1] with z a b
    exact (a.hasFDerivAt.sub b.hasFDerivAt).fderiv
  unfold Hyperbolic.fderivInProof
  rw [e.fderiv_eq, (show HasFDerivAt (fun z => fderiv ℝ f z - fderiv ℝ g z) _ y from
    hf2.hasFDerivAt.sub hg2.hasFDerivAt).fderiv]
  simp only [sub_apply]
  ring

theorem spaceContinuousLinearMapEq {f : Space n → ℝ} {y : Space n} (hf : ContDiffAt ℝ 2 f y) (c : ℝ)
    (v : Space n) : fderivInProof (fun z => c * f z) y v = c * fderivInProof f y v := by
  obtain ⟨hf1, hf2⟩ := coeffIdentity_3 hf
  have e : fderiv ℝ (fun z => c * f z) =ᶠ[𝓝 y] fun z => c • fderiv ℝ f z := by
    filter_upwards [hf1] with z a
    exact (a.hasFDerivAt.const_mul c).fderiv
  unfold Hyperbolic.fderivInProof
  rw [e.fderiv_eq, (show HasFDerivAt (fun z => c • fderiv ℝ f z) _ y from
    hf2.hasFDerivAt.const_smul c).fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

theorem fderivEqZero_38 (c : ℝ) (y v : Space n) : fderivInProof (fun _ => c) y v = 0 := by
  unfold Hyperbolic.fderivInProof
  simp

theorem fderivIdentity_112 {f g : Space n → ℝ} {y : Space n} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v : Space n) :
    fderivInProof (fun z => f z * g z) y v = f y * fderivInProof g y v + fderivInProof f y v * g y +
      (fderiv ℝ f y v * fderiv ℝ g y v + fderiv ℝ f y (I • v) * fderiv ℝ g y (I • v)) / 2 := by
  obtain ⟨hf1, hf2⟩ := coeffIdentity_3 hf
  obtain ⟨hg1, hg2⟩ := coeffIdentity_3 hg
  have e : fderiv ℝ (fun z => f z * g z) =ᶠ[𝓝 y]
      fun z => f z • fderiv ℝ g z + g z • fderiv ℝ f z := by
    filter_upwards [hf1, hg1] with z a b
    exact (a.hasFDerivAt.mul b.hasFDerivAt).fderiv
  have d : HasFDerivAt (fun z => f z • fderiv ℝ g z + g z • fderiv ℝ f z) _ y :=
    ((hf.differentiableAt (by simp)).hasFDerivAt.smul hg2.hasFDerivAt).add
    ((hg.differentiableAt (by simp)).hasFDerivAt.smul hf2.hasFDerivAt)
  unfold Hyperbolic.fderivInProof
  rw [e.fderiv_eq, d.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

theorem fderivIdentity_129 (f : Space n → ℝ) (y v : Space n) :
    fderivInProof_3 f y v = ((fderiv ℝ f y v : ℂ) - I * (fderiv ℝ f y (I • v) : ℂ)) / 2 := by
  have key : fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) := by
    by_cases h : DifferentiableAt ℝ f y
    · exact (ofRealCLM.hasFDerivAt.comp y h.hasFDerivAt).fderiv
    · have h' : ¬ DifferentiableAt ℝ (fun z => (f z : ℂ)) y := fun h' => h (by
        have := reCLM.differentiableAt.comp y h'
        convert this using 1
        funext z
        simp)
      rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt h']
      simp
  simp only [fderivInProof_3, Hyperbolic.endInProof_2, key, ContinuousLinearMap.comp_apply, ofRealCLM_apply]

theorem fderivIdentity_105 (f g : Space n → ℝ) (y v : Space n) :
    2 * (fderivInProof_3 f y v * conj (fderivInProof_3 g y v)).re =
      (fderiv ℝ f y v * fderiv ℝ g y v + fderiv ℝ f y (I • v) * fderiv ℝ g y (I • v)) / 2 := by
  rw [fderivIdentity_129, fderivIdentity_129]
  simp [Complex.mul_re, Complex.mul_im, map_ofNat]
  ring

theorem fderivUnfold (f : Space n → ℝ) (y v : Space n) :
    |fderivInProof f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 := by
  unfold Hyperbolic.fderivInProof
  set A := fderiv ℝ (fderiv ℝ f) y
  have hI : ‖(I • v : Space n)‖ = ‖v‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h1 : |A v v| ≤ ‖A‖ * ‖v‖ ^ 2 := by
    calc |A v v| = ‖A v v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖A‖ * ‖v‖ * ‖v‖ := A.le_opNorm₂ v v
      _ = _ := by ring
  have h2 : |A (I • v) (I • v)| ≤ ‖A‖ * ‖v‖ ^ 2 := by
    calc |A (I • v) (I • v)| = ‖A (I • v) (I • v)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖A‖ * ‖I • v‖ * ‖I • v‖ := A.le_opNorm₂ _ _
      _ = _ := by rw [hI]; ring
  have hp : 0 ≤ ‖A‖ * ‖v‖ ^ 2 := by positivity
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

theorem fderivIdentity_103 {g : Space n → ℂ} {y : Space n} (hg : DifferentiableAt ℝ (fderiv ℝ g) y)
    (u w : Space n) : fderiv ℝ (fun z => fderivInProof_2 g z u) y w =
      (fderiv ℝ (fderiv ℝ g) y w u + I * fderiv ℝ (fderiv ℝ g) y w (I • u)) / 2 := by
  have h1 := hg.hasFDerivAt.clm_apply (hasFDerivAt_const u y)
  have h2 := hg.hasFDerivAt.clm_apply (hasFDerivAt_const (I • u) y)
  have h : HasFDerivAt (fun z => (2 : ℂ)⁻¹ * (fderiv ℝ g z u + I * fderiv ℝ g z (I • u))) _ y :=
    (h1.add (h2.const_mul I)).const_mul _
  have e : (fun z => fderivInProof_2 g z u) =
      fun z => (2 : ℂ)⁻¹ * (fderiv ℝ g z u + I * fderiv ℝ g z (I • u)) := by
    funext z
    simp only [Hyperbolic.fderivInProof_2]
    ring
  rw [e, h.fderiv]
  simp
  ring

theorem fderivIdentity_95 {g : Space n → ℂ} {y : Space n} (hg : ContDiffAt ℝ 2 g y) (u v : Space n) :
    fderivInProof_2 (fun z => fderivInProof_2 g z u) y v = fderivInProof_2 (fun z => fderivInProof_2 g z v) y u := by
  have hs := hg.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hd := (coeffIdentity_3 hg).2
  show (fderiv ℝ (fun z => fderivInProof_2 g z u) y v + I * fderiv ℝ (fun z => fderivInProof_2 g z u) y (I • v)) / 2 =
    (fderiv ℝ (fun z => fderivInProof_2 g z v) y u + I * fderiv ℝ (fun z => fderivInProof_2 g z v) y (I • u)) / 2
  rw [fderivIdentity_103 hd, fderivIdentity_103 hd, fderivIdentity_103 hd, fderivIdentity_103 hd]
  rw [hs.eq u v, hs.eq u (I • v), hs.eq (I • u) v, hs.eq (I • u) (I • v)]
  ring

theorem fderivIdentity_137 {f g : Space n → ℝ} {y : Space n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (v : Space n) :
    fderivInProof_3 (fun z => f z + g z) y v = fderivInProof_3 f y v + fderivInProof_3 g y v := by
  rw [fderivIdentity_129, fderivIdentity_129, fderivIdentity_129, (show HasFDerivAt (fun z => f z + g z) _ y from
    hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  simp
  ring

theorem fderivIdentity_58 {f g : Space n → ℝ} {y : Space n} (h : f =ᶠ[𝓝 y] g) (v : Space n) :
    fderivInProof_3 f y v = fderivInProof_3 g y v := by
  rw [fderivIdentity_129, fderivIdentity_129, h.fderiv_eq]

theorem addIdentity_232 {τ₁ τ₂ : Space n → ℝ} {y : Space n} (h1 : ContDiffAt ℝ 2 τ₁ y)
    (h2 : ContDiffAt ℝ 2 τ₂ y) (φ : Space n → ℝ) (a : Space n) (b : ℂ) :
    polynomialMvPolynomial_2 (τ₁ + τ₂) φ y a b = polynomialMvPolynomial_2 τ₁ φ y a b + polynomialMvPolynomial_2 τ₂ φ y a b := by
  have hl := addIdentity_29 h1 h2 a
  have hr := fderivIdentity_137 (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp)) a
  simp only [polynomialMvPolynomial_2, Pi.add_apply]
  rw [show (τ₁ + τ₂ : Space n → ℝ) = fun z => τ₁ z + τ₂ z from rfl, hl, hr]
  simp only [map_add, mul_add, Complex.add_re]
  ring

theorem mulBoundInProof_66 (φ : Space n → ℝ) (y a : Space n) (b : ℂ) : polynomialMvPolynomial_2 0 φ y a b = 0 := by
  have hl : fderivInProof (0 : Space n → ℝ) y a = 0 := fderivEqZero_38 0 y a
  simp [polynomialMvPolynomial_2, hl, fderivIdentity_129]

theorem sumIdentity_605 (k : ℕ) (t : Fin k → Space n → ℝ) (φ : Space n → ℝ) (y a : Space n)
    (b : ℂ) (h : ∀ i, ContDiffAt ℝ 2 (t i) y) :
    polynomialMvPolynomial_2 (∑ i, t i) φ y a b = ∑ i, polynomialMvPolynomial_2 (t i) φ y a b := by
  induction k with
  | zero => simp [mulBoundInProof_66]
  | succ k ih =>
    have hs : ContDiffAt ℝ 2 (∑ i : Fin k, t i.succ) y := by
      rw [Finset.sum_fn]
      exact ContDiffAt.sum fun i _ => h i.succ
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, addIdentity_232 (h 0) hs,
      ih (fun i => t i.succ) fun i => h i.succ]

theorem eqOfNhdsFderivIdentityEq {τ τ' φ φ' : Space n → ℝ} {y : Space n} (hτ : τ =ᶠ[𝓝 y] τ')
    (hφ : φ =ᶠ[𝓝 y] φ') (a : Space n) (b : ℂ) : polynomialMvPolynomial_2 τ φ y a b = polynomialMvPolynomial_2 τ' φ' y a b := by
  simp only [polynomialMvPolynomial_2]
  rw [hτ.eq_of_nhds, hφ.eq_of_nhds, unfoldFderivEq hτ, unfoldFderivEq hφ, fderivIdentity_58 hτ]

theorem fderivEqZero_37 {f : Space n → ℂ} {z : Space n} (h : f =ᶠ[𝓝 z] 0) : fderiv ℝ f z = 0 := by
  rw [h.fderiv_eq]
  exact fderiv_const_apply (0 : ℂ)

theorem continuousInProof_59 {F : Space n → ℂ} {K O : Set (Space n)} (hK : IsClosed K) (eReal_11 : K ⊆ O)
    (hF : ∀ z ∈ O, ContinuousAt F z) (h0 : ∀ z ∉ K, F z = 0) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ O
  · exact hF z hz
  · have hAdjoinMembership_2 : z ∉ K := fun h => hz (eReal_11 h)
    have e : (fun _ => (0 : ℂ)) =ᶠ[𝓝 z] F := by
      filter_upwards [hK.isOpen_compl.mem_nhds hAdjoinMembership_2] with w hw
      exact (h0 w hw).symm
    exact continuousAt_const.congr e

theorem fderivGt_11 {O : Set (Space n)} {θ : Space n → ℂ} (hθ : ContDiffHasCompactSupportCondition O θ) (c : ℂ) (v : Space n) :
    ContDiffHasCompactSupportCondition O (fun z => (fderiv ℝ θ z v + c * fderiv ℝ θ z (I • v)) / 2) := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have hD := (contDiff_infty_iff_fderiv.mp h1).2
  have hsub : Function.support (fun z => (fderiv ℝ θ z v + c * fderiv ℝ θ z (I • v)) / 2) ⊆
      Function.support (fderiv ℝ θ) := by
    intro z hz h
    rw [Function.mem_support] at hz
    apply hz
    simp [h]
  refine ⟨?_, (h2.fderiv ℝ).mono hsub, (closure_mono hsub).trans
    ((tsupport_fderiv_subset ℝ).trans h3)⟩
  exact ((hD.clm_apply contDiff_const).add
    (contDiff_const.mul (hD.clm_apply contDiff_const))).div_const 2

theorem integrableGtFderiv {h : Space n → ℂ} (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h)
    (w : Space n) : Integrable (fun z => fderiv ℝ h z w) :=
  ((hc.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hs.fderiv_apply ℝ w)

theorem fderivEqZero_22 {h : Space n → ℂ} (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h)
    (w : Space n) : ∫ z, fderiv ℝ h z w = 0 := by
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => (1 : ℂ)) (g := h) (v := w) (by simp) (by simpa using integrableGtFderiv hc hs w)
    (by simpa using hc.continuous.integrable_of_hasCompactSupport hs)
    (fun _ _ => differentiableAt_const _) (fun x _ => hc.differentiable (by simp) x)
  simpa using this

theorem fderivEqZero_31 {h : Space n → ℂ} (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h) (c : ℂ)
    (v : Space n) : ∫ z, (fderiv ℝ h z v + c * fderiv ℝ h z (I • v)) / 2 = 0 := by
  rw [integral_div, integral_add (integrableGtFderiv hc hs v) ((integrableGtFderiv hc hs _).const_mul c),
    integral_const_mul, fderivEqZero_22 hc hs, fderivEqZero_22 hc hs]
  simp

theorem integralIdentity_46 {O : Set (Space n)} {g θ : Space n → ℂ} (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (hθ : ContDiffHasCompactSupportCondition O θ) (D : (Space n → ℂ) → Space n → ℂ)
    (h0 : ∀ f z, fderiv ℝ f z = 0 → D f z = 0) (hint : ∫ z, D (fun z => g z * θ z) z = 0)
    (hprodImpl : ∀ z ∈ O, D (fun z => g z * θ z) z = g z * D θ z + D g z * θ z)
    (hcg : ∀ z ∈ O, ContinuousAt (D g) z) (continuousInProof_100 : Continuous (D θ)) :
    ∫ y in O, g y * D θ y = -∫ y in O, D g y * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have ev : ∀ z ∉ tsupport θ, θ =ᶠ[𝓝 z] 0 := fun z hz => notMem_tsupport_iff_eventuallyEq.mp hz
  have hA : ∀ z ∉ tsupport θ, g z * D θ z = 0 := fun z hz => by
    rw [h0 θ z (fderivEqZero_37 (ev z hz)), mul_zero]
  have hB : ∀ z ∉ tsupport θ, D g z * θ z = 0 := fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have hP : ∀ z ∉ tsupport θ, D (fun z => g z * θ z) z = 0 := fun z hz => by
    refine h0 _ z (fderivEqZero_37 ?_)
    filter_upwards [ev z hz] with w hw
    simp [hw]
  have iA : Integrable (fun z => g z * D θ z) :=
    (continuousInProof_59 (isClosed_tsupport θ) h3 (fun z hz =>
      (hg.continuousOn.continuousAt (hO.mem_nhds hz)).mul continuousInProof_100.continuousAt) hA
      ).integrable_of_hasCompactSupport (HasCompactSupport.intro h2 hA)
  have iMemRules : Integrable (fun z => D g z * θ z) :=
    (continuousInProof_59 (isClosed_tsupport θ) h3 (fun z hz =>
      (hcg z hz).mul h1.continuous.continuousAt) hB
      ).integrable_of_hasCompactSupport (HasCompactSupport.intro h2 hB)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hA z (fun h => hz (h3 h))),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hB z (fun h => hz (h3 h)))]
  have sum : (∫ z, g z * D θ z) + ∫ z, D g z * θ z = 0 := by
    rw [← integral_add iA iMemRules, ← hint]
    congr 1
    funext z
    by_cases hz : z ∈ O
    · rw [hprodImpl z hz]
    · have hz' : z ∉ tsupport θ := fun h => hz (h3 h)
      rw [hA z hz', hB z hz', hP z hz', add_zero]
  exact eq_neg_of_add_eq_zero_left sum

theorem evalEqUniv_2 (hcoordEach : CoordsSpaceFderivMemLpData) {O : Set (Space n)} {g θ : Space n → ℂ} (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (hθ : ContDiffHasCompactSupportCondition O θ) (v : Space n) :
    ContDiffHasCompactSupportCondition O (fun z => g z * θ z) ∧ ContDiffHasCompactSupportCondition O (fun z => conj (θ z)) ∧
    ContDiffHasCompactSupportCondition O (fun z => endInProof_2 θ z v) ∧ ContDiffHasCompactSupportCondition O (fun z => fderivInProof_2 θ z v) ∧
    ∫ y in O, g y * endInProof_2 θ y v = -∫ y in O, endInProof_2 g y v * θ y ∧
    ∫ y in O, g y * fderivInProof_2 θ y v = -∫ y in O, fderivInProof_2 g y v * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have eD : ∀ f : Space n → ℂ, (fun z => endInProof_2 f z v) =
      fun z => (fderiv ℝ f z v + (-I) * fderiv ℝ f z (I • v)) / 2 := fun f => by
    funext z
    simp only [Hyperbolic.endInProof_2]
    ring
  have eB : ∀ f : Space n → ℂ, (fun z => fderivInProof_2 f z v) =
      fun z => (fderiv ℝ f z v + I * fderiv ℝ f z (I • v)) / 2 := fun f => rfl
  have explicitBounds_8 : ContDiffHasCompactSupportCondition O (fun z => endInProof_2 θ z v) := by
    rw [eD]
    exact fderivGt_11 ⟨h1, h2, h3⟩ (-I) v
  have tB : ContDiffHasCompactSupportCondition O (fun z => fderivInProof_2 θ z v) := by
    rw [eB]
    exact fderivGt_11 ⟨h1, h2, h3⟩ I v
  have evalIff_6 : ContDiffHasCompactSupportCondition O (fun z => g z * θ z) := by
    refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, h2.mul_left, tsupport_mul_subset_right.trans h3⟩
    by_cases hz : z ∈ O
    · exact (hg.contDiffAt (hO.mem_nhds hz)).mul h1.contDiffAt
    · have hz' : z ∉ tsupport θ := fun h => hz (h3 h)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz'] with w hw
      simp [hw]
  have submoduleMembership_4 : ContDiffHasCompactSupportCondition O (fun z => conj (θ z)) :=
    ⟨conjCLE.contDiff.comp h1, h2.comp_left (map_zero _),
      (tsupport_comp_subset (map_zero _) θ).trans h3⟩
  have hP1 : ContDiff ℝ 1 (fun z => g z * θ z) := evalIff_6.1.of_le (by simp)
  have dg : ∀ z ∈ O, DifferentiableAt ℝ g z := fun z hz =>
    (hg.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hz)
  have groupInProof_4 : ∀ z, DifferentiableAt ℝ θ z := fun z => h1.differentiable (by simp) z
  refine ⟨evalIff_6, submoduleMembership_4, explicitBounds_8, tB, ?_, ?_⟩
  · refine integralIdentity_46 hO hg ⟨h1, h2, h3⟩ (fun f z => endInProof_2 f z v)
      (fun f z h => by simp [Hyperbolic.endInProof_2, h]) ?_
      (fun z hz => (hcoordEach.ring n g θ z v (dg z hz) (groupInProof_4 z)).2.2.2.2.1)
      (fun z hz => (hcoordEach.smooth n g z v (hg.contDiffAt (hO.mem_nhds hz))).1.continuousAt)
      explicitBounds_8.1.continuous
    have := fderivEqZero_31 hP1 evalIff_6.2.1 (-I) v
    rw [← this, ← eD]
  · refine integralIdentity_46 hO hg ⟨h1, h2, h3⟩ (fun f z => fderivInProof_2 f z v)
      (fun f z h => by simp [Hyperbolic.fderivInProof_2, h]) ?_
      (fun z hz => (hcoordEach.ring n g θ z v (dg z hz) (groupInProof_4 z)).2.2.2.2.2)
      (fun z hz => (hcoordEach.smooth n g z v (hg.contDiffAt (hO.mem_nhds hz))).2.continuousAt)
      tB.1.continuous
    exact fderivEqZero_31 hP1 evalIff_6.2.1 I v

end hcoordEachAddIdentity

theorem hcoordEachAddIdentity : ArithmeticCondition_495 := by
  intro hcoordEach
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n f g c y v hf hg
    refine ⟨hcoordEachAddIdentity.addIdentity_29 hf hg v, hcoordEachAddIdentity.fderivIdentity_7 hf hg v,
      hcoordEachAddIdentity.spaceContinuousLinearMapEq hf c v, hcoordEachAddIdentity.fderivEqZero_38 c y v, ?_⟩
    rw [hcoordEachAddIdentity.fderivIdentity_112 hf hg v, hcoordEachAddIdentity.fderivIdentity_105]
  · intro n f g y v
    exact ⟨hcoordEachAddIdentity.fderivUnfold f y v, fun h => hcoordEachAddIdentity.unfoldFderivEq h v⟩
  · intro n g y u v hg
    exact hcoordEachAddIdentity.fderivIdentity_95 hg u v
  · intro n O g θ v hO hg hθ
    exact hcoordEachAddIdentity.evalEqUniv_2 hcoordEach hO hg hθ v
  · intro n k t φ y a b h
    exact hcoordEachAddIdentity.sumIdentity_605 k t φ y a b h
  · intro n τ τ' φ φ' y a b
    refine ⟨fun h1 h2 => hcoordEachAddIdentity.eqOfNhdsFderivIdentityEq h1 h2 a b, fun hy => ?_⟩
    rw [hcoordEachAddIdentity.eqOfNhdsFderivIdentityEq (notMem_tsupport_iff_eventuallyEq.mp hy)
      (Filter.EventuallyEq.refl _ φ) a b, hcoordEachAddIdentity.mulBoundInProof_66]

end Arithmetic.MilnorWood.L2Extension
