import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.IsLocalMaxOfDerivDerivNegCompLTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem differentiableAtInProof_7 {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) :
    ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f x :=
  (hf.eventually (by simp)).mono fun _ hx => hx.differentiableAt (by norm_num)

private theorem differentiableAtFderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {y : E} (hf : ContDiffAt ℝ 2 f y) : DifferentiableAt ℝ (fderiv ℝ f) y :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

theorem unfoldFderivEq {f g : E → ℝ} {y : E} (h : f =ᶠ[𝓝 y] g) (v : E) : fderivInProof f y v = fderivInProof g y v := by
  unfold fderivInProof
  rw [h.fderiv.fderiv_eq]

theorem fderivIdentity_7 {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    fderivInProof (fun x => f x - g x) y v = fderivInProof f y v - fderivInProof g y v := by
  have h : fderiv ℝ (fun x => f x - g x) =ᶠ[𝓝 y] fderiv ℝ f - fderiv ℝ g :=
    (differentiableAtInProof_7 hf).mp ((differentiableAtInProof_7 hg).mono fun x hgx hfx =>
      fderiv_sub hfx hgx)
  unfold fderivInProof
  rw [h.fderiv_eq, fderiv_sub (differentiableAtFderiv hf) (differentiableAtFderiv hg)]
  simp only [_root_.sub_apply]
  ring

theorem fderivNonneg {w : E → ℝ} {y : E} (hw : ContDiffAt ℝ 2 w y)
    (hminImpl : IsLocalMin w y) (e : E) : 0 ≤ fderiv ℝ (fderiv ℝ w) y e e := by
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨A, hA⟩ : ∃ A, fderiv ℝ (fderiv ℝ w) y e e = A := ⟨_, rfl⟩
  rw [hA] at hneg
  have hLogBound_36 : Tendsto (fun s : ℝ => y + s • e) (𝓝 0) (𝓝 y) := by
    have : Continuous fun s : ℝ => y + s • e := continuous_const.add (continuous_id.smul continuous_const)
    simpa using this.tendsto 0
  have hHasDerivAtIdentity_2 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => y + s • e) e s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const e).const_add y
  have hderiv : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => w (y + s • e) - A / 4 * s ^ 2)
      (fderiv ℝ w (y + s • e) e - A / 4 * (2 * s)) s := by
    filter_upwards [hLogBound_36.eventually (differentiableAtInProof_7 hw)] with s hs
    have h1 : HasDerivAt (fun s : ℝ => w (y + s • e)) (fderiv ℝ w (y + s • e) e) s :=
      hs.hasFDerivAt.comp_hasDerivAt s (hHasDerivAtIdentity_2 s)
    have h2 : HasDerivAt (fun s : ℝ => A / 4 * s ^ 2) (A / 4 * (2 * s)) s := by
      simpa using (hasDerivAt_pow 2 s).const_mul (A / 4)
    exact h1.sub h2
  have hD1 : deriv (fun s : ℝ => w (y + s • e) - A / 4 * s ^ 2) 0 = 0 := by
    rw [hderiv.self_of_nhds.deriv]
    simp [hminImpl.fderiv_eq_zero]
  have hF : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) y) (y + (0 : ℝ) • e) := by
    simpa using (differentiableAtFderiv hw).hasFDerivAt
  have h3 : HasDerivAt (fun s : ℝ => fderiv ℝ w (y + s • e) e) A 0 := by
    have h3a : HasDerivAt (fun s : ℝ => fderiv ℝ w (y + s • e)) (fderiv ℝ (fderiv ℝ w) y e) 0 :=
      hF.comp_hasDerivAt (0 : ℝ) (hHasDerivAtIdentity_2 0)
    have h3bImpl := (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3a
    rw [← hA]
    exact h3bImpl
  have h4 : HasDerivAt (fun s : ℝ => A / 4 * (2 * s)) (A / 2) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_mul (A / 4)
    convert this using 1 <;> first | rfl | ring
  have hD2Impl : deriv (deriv fun s : ℝ => w (y + s • e) - A / 4 * s ^ 2) 0 = A - A / 2 := by
    have heq : deriv (fun s : ℝ => w (y + s • e) - A / 4 * s ^ 2) =ᶠ[𝓝 0]
        fun s => fderiv ℝ w (y + s • e) e - A / 4 * (2 * s) :=
      hderiv.mono fun s hs => hs.deriv
    rw [heq.deriv_eq]
    exact (h3.sub h4).deriv
  have hmax : IsLocalMax (fun s : ℝ => w (y + s • e) - A / 4 * s ^ 2) 0 :=
    isLocalMax_of_deriv_deriv_neg (by rw [hD2Impl]; linarith) hD1 hderiv.self_of_nhds.continuousAt
  have hminImpl_2 : ∀ᶠ s in 𝓝 (0 : ℝ), w y ≤ w (y + s • e) := hLogBound_36.eventually hminImpl
  obtain ⟨s, ⟨hs1, hs2Impl⟩, hs0⟩ :=
    (((hmax.and hminImpl_2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : {(0 : ℝ)}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
  have hs0Impl : s ≠ 0 := hs0
  have hpos : 0 < s ^ 2 := by positivity
  simp only [zero_smul, add_zero] at hs1
  nlinarith

theorem fderivBound_6 {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (hle : ∀ᶠ x in 𝓝 y, g x ≤ f x) (heq : g y = f y) (v : E) :
    fderivInProof g y v ≤ fderivInProof f y v := by
  have hw : ContDiffAt ℝ 2 (fun x => f x - g x) y := hf.sub hg
  have hminImpl : IsLocalMin (fun x => f x - g x) y :=
    hle.mono fun x hx => by simp only [heq, sub_self]; linarith
  have h := fderivIdentity_7 hf hg v
  have h1 := fderivNonneg hw hminImpl v
  have h2 := fderivNonneg hw hminImpl (I • v)
  have h3 : 0 ≤ fderivInProof (fun x => f x - g x) y v := by unfold fderivInProof; positivity
  linarith

theorem fderivContinuousLinearMap {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : G →L[ℝ] ℝ)
    {f : E → G} {y : E} (hf : ContDiffAt ℝ 2 f y) (v : E) :
    |fderivInProof (fun x => L (f x)) y v| ≤ ‖L‖ * ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 := by
  set Φ := ContinuousLinearMap.compL ℝ E G ℝ L
  have hd : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun _ hx => hx.differentiableAt (by norm_num)
  have h : fderiv ℝ (fun x => L (f x)) =ᶠ[𝓝 y] fun x => Φ (fderiv ℝ f x) :=
    hd.mono fun x hx => (L.hasFDerivAt.comp x hx.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun x => Φ (fderiv ℝ f x)) y = Φ.comp (fderiv ℝ (fderiv ℝ f) y) :=
    (Φ.hasFDerivAt.comp y (differentiableAtFderiv hf).hasFDerivAt).fderiv
  have key : ∀ u : E, fderiv ℝ (fderiv ℝ fun x => L (f x)) y u u = L (fderiv ℝ (fderiv ℝ f) y u u) := by
    intro u
    rw [h.fderiv_eq, h2]
    rfl
  have hb : ∀ u : E, |L (fderiv ℝ (fderiv ℝ f) y u u)| ≤ ‖L‖ * ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖u‖ ^ 2 := by
    intro u
    calc |L (fderiv ℝ (fderiv ℝ f) y u u)| ≤ ‖L‖ * ‖fderiv ℝ (fderiv ℝ f) y u u‖ := by
          rw [← Real.norm_eq_abs]; exact L.le_opNorm _
      _ ≤ ‖L‖ * (‖fderiv ℝ (fderiv ℝ f) y‖ * ‖u‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm₂ _ _ _) (norm_nonneg _)
      _ = ‖L‖ * ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖u‖ ^ 2 := by ring
  have hI : ‖(I • v : E)‖ = ‖v‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hvImpl := hb v
  have polynomialInProof_118 := hb (I • v)
  rw [hI] at polynomialInProof_118
  unfold fderivInProof
  rw [key, key, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hK : 0 ≤ ‖L‖ * ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 := by positivity
  have := abs_add_le (L (fderiv ℝ (fderiv ℝ f) y v v)) (L (fderiv ℝ (fderiv ℝ f) y (I • v) (I • v)))
  rw [div_le_iff₀ (by norm_num)]
  linarith

end Arithmetic.Hyperbolic.IsLocalMaxOfDerivDerivNegCompLTheory
