module

public import P.GaloisPrimeEstimates.ChebyshevLaplaceTransforms.AnalyticAtGtSub

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem subDistinct_2 {s : ℂ} (hs : s.re < 1) :
    1 - s ≠ 0 ∧ 2 - s ≠ 0 ∧ 3 - s ≠ 0 := by
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩ <;>
  · have h2 := congrArg Complex.re h0
    simp at h2
    linarith

theorem addNeZero_16 {s : ℂ} {δ : ℝ} (hs : -δ < s.re) : s + δ ≠ 0 := by
  intro h0
  have h2 := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h2
  linarith

theorem analyticAtGtPow {s : ℂ} (hs : s.re < 1) :
    AnalyticAt ℂ (fun z : ℂ => 4 * (z ^ 2 - 6 * z + 11) / ((1 - z) * (2 - z) * (3 - z))) s := by
  obtain ⟨h1, h2, h3⟩ := subDistinct_2 hs
  have hnum : AnalyticAt ℂ (fun z : ℂ => 4 * (z ^ 2 - 6 * z + 11)) s := by fun_prop
  have hden : AnalyticAt ℂ (fun z : ℂ => (1 - z) * (2 - z) * (3 - z)) s := by fun_prop
  exact hnum.div hden (mul_ne_zero (mul_ne_zero h1 h2) h3)

theorem analyticAtGtAdd {s : ℂ} (hs : s.re < 1) :
    AnalyticAt ℂ (fun z : ℂ => 12 / (1 - z) - 24 / (2 - z) + 12 / (3 - z)) s := by
  obtain ⟨h1, h2, h3⟩ := subDistinct_2 hs
  exact ((analyticAtGtSub h1).sub (analyticAtGtSub h2)).add
    (analyticAtGtSub h3)

theorem analyticAtGtAdd_4 {a b d s : ℂ} (hs : s.re < 1) :
    AnalyticAt ℂ (fun z : ℂ => a / (1 - z) - b / (2 - z) + d / (3 - z)) s := by
  obtain ⟨h1, h2, h3⟩ := subDistinct_2 hs
  exact ((analyticAtGtSub h1).sub (analyticAtGtSub h2)).add
    (analyticAtGtSub h3)

theorem existsAnalyticOnNhd
    (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {δ : ℝ} (hδ : 0 < δ) (hLe_2 : δ ≤ 1 / 2) (hkbImpl : DepBoxCondition δ) :
    ∃ B : ℂ → ℂ, AnalyticOnNhd ℂ B {s : ℂ | -δ < s.re ∧ s.re < 1} ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZetaInProof h R s = B s := by
  obtain ⟨L, hL⟩ := existsNNRealLipschitzOnWith
  have hCNotMemAdjoin := hREq hh hR hR' hsum
  have hlim := tendstoAtTop_13 hh hR hR' hsum
  have hA0Impl : AnalyticAt ℂ (riemannZetaInProof h R) 0 :=
    analyticAtInProof_25 hh hR hR' (by simp)
  set A := riemannZetaInProof h R with hA
  set c := (A 0).re with hc
  obtain ⟨sublatticeSub_2, hBallMembership⟩ := existsNNRealLipschitzOnWith_2 (a := ![12, -24, 12]) finCasesLt hL
  have hLipschitzOnWithIdentity : LipschitzOnWith sublatticeSub_2 ioiRexp (Ici 0) := hBallMembership
  have hTendstoGtAtImInfty : Tendsto ioiRexp atTop (𝓝 (4 * c)) := by
    have h1 := tendstoIoiRexp (a := ![12, -24, 12]) finCasesLt hL hlim
    have h2 : c * ∑ k, (![12, -24, 12] : Fin 3 → ℝ) k / (![1, 2, 3] : Fin 3 → ℝ) k = 4 * c := by
      simp [Fin.sum_univ_three]
      ring
    rw [h2] at h1
    exact h1
  obtain ⟨C, hC⟩ := atTopGeLog (by linarith) hkbImpl
  obtain ⟨C', hC'⟩ := atTopLeRexp hδ (Real.log_pos one_lt_two) hTendstoGtAtImInfty hC
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hC'
  set f : ℝ → ℝ := fun t => ioiRexp t - 4 * c + C' * rexp (-δ * t) with hf
  set mkSingle : ℂ → ℂ := fun s => ∫ t in Ioi (0 : ℝ), (iocPrimeExp t : ℂ) * Complex.exp (-s * t)
    with isHomogeneousTotalDegree_4
  set P : ℂ → ℂ := fun s => 12 * mkSingle 1 / (1 - s) - 24 * mkSingle 2 / (2 - s) + 12 * mkSingle 3 / (3 - s)
    with hP
  set q : ℂ → ℂ := fun s => 4 * (s ^ 2 - 6 * s + 11) / ((1 - s) * (2 - s) * (3 - s)) with hq
  set F : ℂ → ℂ := fun s => (12 / (1 - s) - 24 / (2 - s) + 12 / (3 - s)) * dslope A 0 s +
    c * q s - P s + C' / (s + δ) with hF
  have hfunImpl : ∀ s : ℂ, (fun t : ℝ => (f t : ℂ) * Complex.exp (-s * t)) = fun t : ℝ =>
      ((ioiRexp t : ℂ) * Complex.exp (-s * t) - (4 * (c : ℂ)) * Complex.exp (-s * t)) +
        (C' : ℂ) * ((rexp (-δ * t) : ℂ) * Complex.exp (-s * t)) := by
    intro s
    funext t
    simp only [hf]
    push_cast
    ring
  have hSecondIdentity : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => (ioiRexp t : ℂ) * Complex.exp (-s * t)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ => (4 * (c : ℂ)) * Complex.exp (-s * t)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ => (C' : ℂ) * ((rexp (-δ * t) : ℂ) * Complex.exp (-s * t)))
        (Ioi 0) := by
    intro s hs
    have hsδ : 0 < s.re + δ := by linarith
    exact ⟨integrableOnGtExp_2 hLipschitzOnWithIdentity hs,
      (integrableOn_exp_mul_complex_Ioi (a := -s) (by simp; linarith) 0).const_mul _,
      (integrableOnGtRexp_2 hsδ).const_mul _⟩
  have hIsIntegralEqIsAlgebraic : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => (f t : ℂ) * Complex.exp (-s * t)) (Ioi 0) := by
    intro s hs
    obtain ⟨hi1, hi2Impl, hDivXIdentity⟩ := hSecondIdentity s hs
    rw [hfunImpl]
    exact (hi1.sub hi2Impl).add hDivXIdentity
  have hRiemannZeta : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      ∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-s * t) = F s := by
    intro s hs hs1
    obtain ⟨hi1, hi2Impl, hDivXIdentity⟩ := hSecondIdentity s hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    have hsδ : 0 < s.re + δ := by linarith
    have hAddEqBy_47 : s + δ ≠ 0 := addNeZero_16 (by linarith)
    obtain ⟨h1, h2, h3⟩ := subDistinct_2 hs1
    have hi12 : IntegrableOn (fun t : ℝ => (ioiRexp t : ℂ) * Complex.exp (-s * t) -
        (4 * (c : ℂ)) * Complex.exp (-s * t)) (Ioi 0) := hi1.sub hi2Impl
    rw [hfunImpl, integral_add hi12 hDivXIdentity, integral_sub hi1 hi2Impl, integral_const_mul,
      integral_const_mul, ioiIdentity_6 hL hs hs1, ioiIdentity_3 hs,
      ioiEqAdd hsδ, ioiIdentity (R := R) hsum hs]
    simp only [hF, hP, hq, isHomogeneousTotalDegree_4]
    rw [dslope_of_ne _ hs0, slope_def_module, smul_eq_mul, ← hCNotMemAdjoin]
    field_simp
    ring
  have hcast : ∀ σ t : ℝ, (f t : ℂ) * Complex.exp (-(σ : ℂ) * t) =
      ((f t * rexp (-σ * t) : ℝ) : ℂ) := by
    intro σ t
    push_cast
    ring_nf
  have hCircleIntegrableIdentity : ∀ σ : ℝ, 0 < σ →
      IntegrableOn (fun t : ℝ => f t * rexp (-σ * t)) (Ioi 0) := by
    intro σ hσ
    have h2 := (hIsIntegralEqIsAlgebraic σ (by simpa using hσ)).re
    refine IntegrableOn.congr_fun h2 (fun t _ => ?_) measurableSet_Ioi
    simp only [hcast, RCLike.re_to_complex, Complex.ofReal_re]
  have hAnalyticOnNhdIdentity : ∀ σ : ℝ, -δ < σ → σ < 1 → AnalyticAt ℂ F σ := by
    intro σ hσ hσ1
    have hσ2 : -1 / 2 < σ := by linarith
    have hreImpl : (σ : ℂ).re < 1 := by simpa using hσ1
    have hArithmeticActionMemA_2 : AnalyticAt ℂ A σ := analyticAtInProof_14 hh hR hR'
      (by simpa using hσ2) (riemannZetaNeZero_2 hσ2)
    have hNeInProof : (σ : ℂ) + δ ≠ 0 := addNeZero_16 (by simpa using hσ)
    rw [hF]
    exact ((((analyticAtGtAdd hreImpl).mul (analyticAtDslope hA0Impl hArithmeticActionMemA_2)).add
      (analyticAt_const.mul (analyticAtGtPow hreImpl))).sub
      (analyticAtGtAdd_4 hreImpl)).add
      (analyticAt_const.div (analyticAt_id.add analyticAt_const) hNeInProof)
  have hpos : ∀ t ≥ t₀, 0 ≤ f t := by
    intro t ht
    have h3 := ht₀ t ht
    simp only [hf]
    linarith
  have hAnalyticAtEqAnalyticAtConst := integrableOnGtRexp_3 (f := f) (F := F) (σ₁ := 0) (σ₂ := 1)
    zero_lt_one hpos hCircleIntegrableIdentity hAnalyticOnNhdIdentity
    (fun σ hσ hσ1 => (hRiemannZeta σ (by simpa using hσ) (by simpa using hσ1)).symm)
  have hE := analyticOnNhdGtIoi (f := fun t => (f t : ℂ)) (σ₀ := -δ) (fun σ hσ =>
    IntegrableOn.congr_fun (Integrable.ofReal (hAnalyticAtEqAnalyticAtConst σ hσ)) (fun t _ => (hcast σ t).symm)
      measurableSet_Ioi)
  refine ⟨fun s => (c : ℂ) + s * ((1 - s) * (2 - s) * (3 - s) / 24) *
    ((∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-s * t)) - c * q s + P s - C' / (s + δ)),
    fun s hs => ?_, fun s hs hs1 => ?_⟩
  · have hs1 : s.re < 1 := hs.2
    have hNeInProof : s + δ ≠ 0 := addNeZero_16 hs.1
    have aevalEqEvalEval : AnalyticAt ℂ (fun z : ℂ => z * ((1 - z) * (2 - z) * (3 - z) / 24)) s := by
      fun_prop
    have hq' : AnalyticAt ℂ q s := by
      rw [hq]
      exact analyticAtGtPow hs1
    have hP' : AnalyticAt ℂ P s := by
      rw [hP]
      exact analyticAtGtAdd_4 hs1
    exact analyticAt_const.add (aevalEqEvalEval.mul ((((hE s hs.1).sub (analyticAt_const.mul hq')).add
      hP').sub (analyticAt_const.div (analyticAt_id.add analyticAt_const) hNeInProof)))
  · have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    obtain ⟨h1, h2, h3⟩ := subDistinct_2 hs1
    have hAddEqBy_47 : s + δ ≠ 0 := addNeZero_16 (by linarith)
    show A s = (c : ℂ) + s * ((1 - s) * (2 - s) * (3 - s) / 24) *
      ((∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-s * t)) - c * q s + P s - C' / (s + δ))
    rw [hRiemannZeta s hs hs1, hF]
    simp only
    rw [dslope_of_ne _ hs0, slope_def_module, smul_eq_mul, ← hCNotMemAdjoin]
    field_simp
    ring

end ZeroFreeHalfPlane
