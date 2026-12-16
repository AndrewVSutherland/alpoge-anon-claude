import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic.Hyperbolic.ArithmeticHyperbolicCondition_8.FderivStarStarLTheory

open Arithmetic.Hyperbolic

variable {f g : ℂ → ℂ} {z : ℂ}

private lemma fderivIdentity_25 (f : ℂ → ℂ) (z : ℂ) : fderivInProof_2 f z 1 = (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2 := by
  simp [fderivInProof_2]

private lemma fderivIdentity_20 (f : ℂ → ℂ) (z : ℂ) : endInProof_2 f z 1 = (fderiv ℝ f z 1 - I * fderiv ℝ f z I) / 2 := by
  simp [endInProof_2]

private lemma fderivEqAdd_2 {L : ℂ →L[ℝ] ℂ} (h : HasFDerivAt f L z) : fderivInProof_2 f z 1 = (L 1 + I * L I) / 2 := by
  rw [fderivIdentity_25, h.fderiv]

private lemma mulIdentity_538 {L : ℂ →L[ℝ] ℂ} (h : HasFDerivAt f L z) : endInProof_2 f z 1 = (L 1 - I * L I) / 2 := by
  rw [fderivIdentity_20, h.fderiv]

private lemma fderivIdentity_50 (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    fderivInProof_2 (fun t => f t * g t) z 1 = fderivInProof_2 f z 1 * g z + f z * fderivInProof_2 g z 1 := by
  rw [fderivEqAdd_2 (f := fun t => f t * g t) (hf.hasFDerivAt.mul hg.hasFDerivAt), fderivIdentity_25, fderivIdentity_25]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma fderivIdentity_51 (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    fderivInProof_2 (fun t => f t - g t) z 1 = fderivInProof_2 f z 1 - fderivInProof_2 g z 1 := by
  rw [fderivEqAdd_2 (f := fun t => f t - g t) (hf.hasFDerivAt.sub hg.hasFDerivAt), fderivIdentity_25, fderivIdentity_25]
  simp only [sub_apply]
  ring

private lemma subIdentity_136 (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    endInProof_2 (fun t => f t - g t) z 1 = endInProof_2 f z 1 - endInProof_2 g z 1 := by
  rw [mulIdentity_538 (f := fun t => f t - g t) (hf.hasFDerivAt.sub hg.hasFDerivAt), fderivIdentity_20, fderivIdentity_20]
  simp only [sub_apply]
  ring

private lemma fderivEqStar (f : ℂ → ℂ) (z : ℂ) : fderivInProof_2 (fun t => star (f t)) z 1 = star (endInProof_2 f z 1) := by
  simp only [fderivIdentity_25, fderivIdentity_20, fderiv_star]
  simp

private lemma starIdentity_22 (f : ℂ → ℂ) (z : ℂ) : endInProof_2 (fun t => star (f t)) z 1 = star (fderivInProof_2 f z 1) := by
  simp only [fderivIdentity_25, fderivIdentity_20, fderiv_star]
  simp
  ring

private lemma fderivEqDeriv_9 (h : DifferentiableAt ℂ f z) (v : ℂ) : fderiv ℝ f z v = v * deriv f z := by
  rw [(h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp

private lemma mulIdentity_757 (c : ℂ) : I * (I * c) = -c := by
  rw [← mul_assoc, I_mul_I]; ring

private lemma fderivEqZero_41 (h : DifferentiableAt ℂ f z) : fderivInProof_2 f z 1 = 0 := by
  rw [fderivIdentity_25, fderivEqDeriv_9 h, fderivEqDeriv_9 h, mulIdentity_757]
  ring

private lemma derivIdentity_21 (h : DifferentiableAt ℂ f z) : endInProof_2 f z 1 = deriv f z := by
  rw [fderivIdentity_20, fderivEqDeriv_9 h, fderivEqDeriv_9 h, mulIdentity_757]
  ring

private lemma contDiffAtGtFderiv_3 (h : ContDiffAt ℝ 2 f z) : ContDiffAt ℝ 1 (fun t => fderivInProof_2 f t 1) z := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) z := h.fderiv_right (m := 1) (by norm_num)
  simp only [fderivInProof_2]
  exact ((hc.clm_apply contDiffAt_const).add (contDiffAt_const.mul (hc.clm_apply contDiffAt_const))).div_const 2

private lemma contDiffAtGt_3 (h : ContDiffAt ℝ 2 f z) : ContDiffAt ℝ 1 (fun t => endInProof_2 f t 1) z := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) z := h.fderiv_right (m := 1) (by norm_num)
  simp only [endInProof_2]
  exact ((hc.clm_apply contDiffAt_const).sub (contDiffAt_const.mul (hc.clm_apply contDiffAt_const))).div_const 2

private lemma continuousAtGtFderiv_2 (h : ContDiffAt ℝ 1 f z) : ContinuousAt (fun t => fderivInProof_2 f t 1) z := by
  have hc : ContinuousAt (fderiv ℝ f) z := (h.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [fderivInProof_2]
  exact ((hc.clm_apply continuousAt_const).add (continuousAt_const.mul (hc.clm_apply continuousAt_const))).div_const 2

private lemma continuousAtGt_5 (h : ContDiffAt ℝ 1 f z) : ContinuousAt (fun t => endInProof_2 f t 1) z := by
  have hc : ContinuousAt (fderiv ℝ f) z := (h.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [endInProof_2]
  exact ((hc.clm_apply continuousAt_const).sub (continuousAt_const.mul (hc.clm_apply continuousAt_const))).div_const 2

private lemma contDiffAtGtStar {n : WithTop ℕ∞} (h : ContDiffAt ℝ n f z) : ContDiffAt ℝ n (fun t => star (f t)) z :=
  ((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp z h

private lemma fderivIdentity_30 (h : ContDiffAt ℝ 2 f z) :
    fderivInProof_2 (fun t => endInProof_2 f t 1) z 1 = endInProof_2 (fun t => fderivInProof_2 f t 1) z 1 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs : IsSymmSndFDerivAt ℝ f z := h.isSymmSndFDerivAt (by simp)
  have key : ∀ u, HasFDerivAt (fun t => fderiv ℝ f t u) ((fderiv ℝ (fderiv ℝ f) z).flip u) z := fun u => by
    simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const u z)
  have e1 : (fun t => endInProof_2 f t 1) = fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 - I * fderiv ℝ f t I) := by
    funext t; rw [fderivIdentity_20]; ring
  have e2 : (fun t => fderivInProof_2 f t 1) = fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 + I * fderiv ℝ f t I) := by
    funext t; rw [fderivIdentity_25]; ring
  rw [e1, e2, fderivEqAdd_2 (f := fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 - I * fderiv ℝ f t I))
      (((key 1).sub ((key I).const_mul I)).const_mul (1 / 2 : ℂ)),
    mulIdentity_538 (f := fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 + I * fderiv ℝ f t I))
      (((key 1).add ((key I).const_mul I)).const_mul (1 / 2 : ℂ))]
  simp only [smul_apply, sub_apply, add_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [hs I 1]
  ring

private lemma circleAverageEqZero {h : ℂ → ℂ} (hh : ∀ z ∈ sphere (0 : ℂ) 1, h z = 0) :
    Real.circleAverage h 0 1 = 0 := by
  have : ∀ θ, h (circleMap 0 1 θ) = 0 := fun θ => hh _ (by simp)
  simp [Real.circleAverage, this]

private lemma integrableOnBall_2 {E : Type} [NormedAddCommGroup E] {h : ℂ → E}
    (hc : ∀ z ∈ closedBall (0 : ℂ) 1, ContinuousAt h z) : IntegrableOn h (ball 0 1) :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1)
    (fun z hz => (hc z hz).continuousWithinAt)).mono_set ball_subset_closedBall

private lemma normLeStar (u v c m ω : ℂ) :
    ‖u‖ ^ 2 ≤ ‖v + star c‖ ^ 2 +
      ((m * star ω + u * star u) - (v * star v + ω * star m) - v * (2 * c)).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  norm_num
  nlinarith [sq_nonneg c.re, sq_nonneg c.im]

theorem ballBound_3 (hG : ClosedBallContDiffAtCondition) (P a b : ℂ → ℂ)
    (hP : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 P z)
    (ha : AnalyticOnNhd ℂ a (closedBall 0 1)) (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (hSphereMembership_4 : ∀ z ∈ sphere (0 : ℂ) 1, P z = a z + star (b z)) :
    ∫ z in ball (0 : ℂ) 1, ‖endInProof_2 P z 1 - deriv a z‖ ^ 2 ≤ ∫ z in ball (0 : ℂ) 1, ‖fderivInProof_2 P z 1‖ ^ 2 := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ → ℂ, w = fun t => P t - a t - star (b t) := ⟨_, rfl⟩
  obtain ⟨G, differentiableAtInProof_33⟩ : ∃ G : ℂ → ℂ, G = fun t =>
      endInProof_2 w t 1 * star (w t) - w t * star (fderivInProof_2 w t 1) - w t * (2 * deriv b t) := ⟨_, rfl⟩
  have ha2Impl : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 a z := fun z hz =>
    ((ha z hz).contDiffAt).restrict_scalars ℝ
  have hb2 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 b z := fun z hz =>
    ((hb z hz).contDiffAt).restrict_scalars ℝ
  have hw2Impl : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 w z := fun z hz => by
    rw [hw]; exact ((hP z hz).sub (ha2Impl z hz)).sub (contDiffAtGtStar (hb2 z hz))
  have hb' : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun t => 2 * deriv b t) z := fun z hz =>
    analyticAt_const.mul (hb z hz).deriv
  have hd2Impl : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 (fun t => 2 * deriv b t) z := fun z hz =>
    ((hb' z hz).contDiffAt).restrict_scalars ℝ
  have hG1Impl : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 G z := fun z hz => by
    have h1 := contDiffAtGt_3 (hw2Impl z hz)
    have h2 := contDiffAtGtFderiv_3 (hw2Impl z hz)
    have h3 : ContDiffAt ℝ 1 w z := (hw2Impl z hz).of_le (by norm_num)
    rw [differentiableAtInProof_33]
    exact ((h1.mul (contDiffAtGtStar h3)).sub (h3.mul (contDiffAtGtStar h2))).sub (h3.mul (hd2Impl z hz))
  have key : ∀ z ∈ ball (0 : ℂ) 1, ‖endInProof_2 P z 1 - deriv a z‖ ^ 2 ≤ ‖fderivInProof_2 P z 1‖ ^ 2 + (fderivInProof_2 G z 1).re := by
    intro z hz'
    have hz := ball_subset_closedBall hz'
    have derivationSubmodule : DifferentiableAt ℝ P z := (hP z hz).differentiableAt (by norm_num)
    have uniformPointsSucc : DifferentiableAt ℂ a z := (ha z hz).differentiableAt
    have dbImpl : DifferentiableAt ℂ b z := (hb z hz).differentiableAt
    have hDifferentiableAtEqRestrictScalars : DifferentiableAt ℝ a z := uniformPointsSucc.restrictScalars ℝ
    have hDifferentiableAtIdentity_15 : DifferentiableAt ℝ (fun t => star (b t)) z :=
      (contDiffAtGtStar (hb2 z hz)).differentiableAt (by norm_num)
    have mulIdentity_9 : DifferentiableAt ℝ w z := (hw2Impl z hz).differentiableAt (by norm_num)
    have D1 : DifferentiableAt ℝ (fun t => endInProof_2 w t 1) z :=
      (contDiffAtGt_3 (hw2Impl z hz)).differentiableAt (by norm_num)
    have hDifferentiableAtIdentity_9 : DifferentiableAt ℝ (fun t => star (w t)) z :=
      (contDiffAtGtStar (hw2Impl z hz)).differentiableAt (by norm_num)
    have hDifferentiableAtIdentity_14 : DifferentiableAt ℝ (fun t => star (fderivInProof_2 w t 1)) z :=
      (contDiffAtGtStar (contDiffAtGtFderiv_3 (hw2Impl z hz))).differentiableAt (by norm_num)
    have hDifferentiableAtEqHb : DifferentiableAt ℂ (fun t => 2 * deriv b t) z := (hb' z hz).differentiableAt
    have hDifferentiableAtEqRestrictScalars_2 : DifferentiableAt ℝ (fun t => 2 * deriv b t) z := hDifferentiableAtEqHb.restrictScalars ℝ
    have hDerivIdentity_4 : endInProof_2 w z 1 = endInProof_2 P z 1 - deriv a z := by
      rw [hw, subIdentity_136 (f := fun t => P t - a t) (g := fun t => star (b t)) (derivationSubmodule.sub hDifferentiableAtEqRestrictScalars) hDifferentiableAtIdentity_15,
        subIdentity_136 derivationSubmodule hDifferentiableAtEqRestrictScalars, derivIdentity_21 uniformPointsSucc, starIdentity_22, fderivEqZero_41 dbImpl, star_zero, sub_zero]
    have hFderivIdentity_12 : fderivInProof_2 w z 1 = fderivInProof_2 P z 1 - star (deriv b z) := by
      rw [hw, fderivIdentity_51 (f := fun t => P t - a t) (g := fun t => star (b t)) (derivationSubmodule.sub hDifferentiableAtEqRestrictScalars) hDifferentiableAtIdentity_15,
        fderivIdentity_51 derivationSubmodule hDifferentiableAtEqRestrictScalars, fderivEqZero_41 uniformPointsSucc, fderivEqStar, derivIdentity_21 dbImpl, sub_zero]
    have hDLeCard : fderivInProof_2 G z 1 = (fderivInProof_2 (fun t => endInProof_2 w t 1) z 1 * star (w z) + endInProof_2 w z 1 * star (endInProof_2 w z 1)) -
        (fderivInProof_2 w z 1 * star (fderivInProof_2 w z 1) + w z * star (endInProof_2 (fun t => fderivInProof_2 w t 1) z 1)) -
        fderivInProof_2 w z 1 * (2 * deriv b z) := by
      rw [differentiableAtInProof_33, fderivIdentity_51 (f := fun t => endInProof_2 w t 1 * star (w t) - w t * star (fderivInProof_2 w t 1))
          (g := fun t => w t * (2 * deriv b t)) ((D1.mul hDifferentiableAtIdentity_9).sub (mulIdentity_9.mul hDifferentiableAtIdentity_14)) (mulIdentity_9.mul hDifferentiableAtEqRestrictScalars_2),
        fderivIdentity_51 (f := fun t => endInProof_2 w t 1 * star (w t)) (g := fun t => w t * star (fderivInProof_2 w t 1))
          (D1.mul hDifferentiableAtIdentity_9) (mulIdentity_9.mul hDifferentiableAtIdentity_14),
        fderivIdentity_50 D1 hDifferentiableAtIdentity_9, fderivIdentity_50 mulIdentity_9 hDifferentiableAtIdentity_14, fderivIdentity_50 mulIdentity_9 hDifferentiableAtEqRestrictScalars_2, fderivEqStar, fderivEqStar, fderivEqZero_41 hDifferentiableAtEqHb]
      ring
    rw [fderivIdentity_30 (hw2Impl z hz)] at hDLeCard
    have hP' : fderivInProof_2 P z 1 = fderivInProof_2 w z 1 + star (deriv b z) := by rw [hFderivIdentity_12]; ring
    rw [hDLeCard, ← hDerivIdentity_4, hP']
    exact normLeStar _ _ _ _ _
  have hwS : ∀ z ∈ sphere (0 : ℂ) 1, w z = 0 := fun z hz => by
    rw [hw]; simp [hSphereMembership_4 z hz]
  have realInProof_78 : Real.circleAverage (fun z => G z * z) 0 1 = 0 :=
    circleAverageEqZero fun z hz => by rw [differentiableAtInProof_33]; simp [hwS z hz]
  have i1Impl : IntegrableOn (fun z => ‖endInProof_2 P z 1 - deriv a z‖ ^ 2) (ball 0 1) := integrableOnBall_2 fun z hz =>
    ((continuousAtGt_5 ((hP z hz).of_le (by norm_num))).sub (ha z hz).deriv.continuousAt).norm.pow 2
  have i2Impl : IntegrableOn (fun z => ‖fderivInProof_2 P z 1‖ ^ 2) (ball 0 1) := integrableOnBall_2 fun z hz =>
    (continuousAtGtFderiv_2 ((hP z hz).of_le (by norm_num))).norm.pow 2
  have i3Impl : IntegrableOn (fun z => fderivInProof_2 G z 1) (ball 0 1) := integrableOnBall_2 fun z hz =>
    continuousAtGtFderiv_2 (hG1Impl z hz)
  have i4Impl : IntegrableOn (fun z => (fderivInProof_2 G z 1).re) (ball 0 1) := integrableOnBall_2 fun z hz =>
    Complex.continuous_re.continuousAt.comp (continuousAtGtFderiv_2 (hG1Impl z hz))
  have hreImpl := integral_re (𝕜 := ℂ) i3Impl
  simp only [RCLike.re_to_complex] at hreImpl
  calc ∫ z in ball (0 : ℂ) 1, ‖endInProof_2 P z 1 - deriv a z‖ ^ 2
      ≤ ∫ z in ball (0 : ℂ) 1, (‖fderivInProof_2 P z 1‖ ^ 2 + (fderivInProof_2 G z 1).re) :=
        setIntegral_mono_on i1Impl (i2Impl.add i4Impl) measurableSet_ball key
    _ = ∫ z in ball (0 : ℂ) 1, ‖fderivInProof_2 P z 1‖ ^ 2 := by
        rw [integral_add i2Impl i4Impl, hreImpl, hG.2 G hG1Impl, realInProof_78]
        simp

end Arithmetic.Hyperbolic.ArithmeticHyperbolicCondition_8.FderivStarStarLTheory
