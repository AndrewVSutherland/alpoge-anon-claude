import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.IsLocalMinOnHasFDerivWithinAtTheory

private def continuousLinearMapConjCLE (D : ℂ → ℝ) (z : ℂ) : ℂ := (fderiv ℝ D z 1 : ℂ) - I * (fderiv ℝ D z I : ℂ)

private theorem contDiffAtFderiv_4 {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) :
    ContDiffAt ℝ 1 (fderiv ℝ D) z :=
  hD.fderiv_right (by norm_num)

private theorem contDiffAtInProof_12 {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) : ContDiffAt ℝ 1 (continuousLinearMapConjCLE D) z := by
  have h1 := contDiffAtFderiv_4 hD
  have ha : ContDiffAt ℝ 1 (fun w => (fderiv ℝ D w 1 : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z (h1.clm_apply contDiffAt_const)
  have hb : ContDiffAt ℝ 1 (fun w => (fderiv ℝ D w I : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z (h1.clm_apply contDiffAt_const)
  exact ha.sub (contDiffAt_const.mul hb)

private theorem hasFDerivAtGtFderiv_3 {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) (u : ℂ) :
    HasFDerivAt (fun w => (fderiv ℝ D w u : ℂ))
      (ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ D) z))) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ D) z := (contDiffAtFderiv_4 hD).differentiableAt (by norm_num)
  exact ofRealCLM.hasFDerivAt.comp z ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp z hd.hasFDerivAt)

private theorem fderivIdentity_70 {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) :
    fderivInProof_2 (continuousLinearMapConjCLE D) z 1 = ((2 * fderivInProof D z 1 : ℝ) : ℂ) := by
  have hsymm := hD.isSymmSndFDerivAt (by simp)
  have h := (hasFDerivAtGtFderiv_3 hD 1).sub ((hasFDerivAtGtFderiv_3 hD I).const_mul I)
  have hg : fderiv ℝ (continuousLinearMapConjCLE D) z = _ := h.fderiv
  simp only [fderivInProof_2, fderivInProof, hg]
  simp
  rw [hsymm I 1]
  linear_combination (-(fderiv ℝ (fderiv ℝ D) z I I : ℂ) / 2) * I_sq

private theorem mulEqFderiv_2 {D : ℂ → ℝ} (z : ℂ) : (continuousLinearMapConjCLE D z * z).re = fderiv ℝ D z z := by
  have hz : z = z.re • (1 : ℂ) + z.im • I := by
    apply Complex.ext <;> simp
  have : fderiv ℝ D z z = z.re * fderiv ℝ D z 1 + z.im * fderiv ℝ D z I := by
    rw [congrArg (fderiv ℝ D z) hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [this, continuousLinearMapConjCLE]
  simp [Complex.mul_re]
  ring

private theorem fderivNonpos_2 {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) (hz : z ∈ sphere (0 : ℂ) 1)
    (hminImpl : ∀ w ∈ closedBall (0 : ℂ) 1, D z ≤ D w) : fderiv ℝ D z z ≤ 0 := by
  have hzcImpl : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  have hloc : IsLocalMinOn D (closedBall (0 : ℂ) 1) z := (show IsMinOn D _ z from hminImpl).isLocalMinOn
  have hcone : -z ∈ posTangentConeAt (closedBall (0 : ℂ) 1) z := by
    apply mem_posTangentConeAt_of_segment_subset
    exact (convex_closedBall 0 1).segment_subset hzcImpl (by simp)
  have hdiff : DifferentiableAt ℝ D z := hD.differentiableAt (by norm_num)
  have := hloc.hasFDerivWithinAt_nonneg hdiff.hasFDerivAt.hasFDerivWithinAt hcone
  rw [map_neg] at this
  linarith

theorem ballNonpos (hG : ClosedBallContDiffAtCondition) {D : ℂ → ℝ} (hD : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 D z)
    (hpos : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ D z) (hzeroImpl : ∀ z ∈ sphere (0 : ℂ) 1, D z = 0) :
    ∫ z in ball (0 : ℂ) 1, fderivInProof D z 1 ≤ 0 := by
  have hContDiffAt := hG.2 (continuousLinearMapConjCLE D) fun z hz => contDiffAtInProof_12 (hD z hz)
  rw [setIntegral_congr_fun measurableSet_ball
    (fun z hz => fderivIdentity_70 (hD z (ball_subset_closedBall hz))), integral_complex_ofReal,
    integral_const_mul] at hContDiffAt
  have hcont : ContinuousOn (fun z => continuousLinearMapConjCLE D z * z) (sphere (0 : ℂ) 1) := fun z hz =>
    ((contDiffAtInProof_12 (hD z (sphere_subset_closedBall hz))).continuousAt.mul continuousAt_id).continuousWithinAt
  have hint : CircleIntegrable (fun z => continuousLinearMapConjCLE D z * z) 0 1 := hcont.circleIntegrable zero_le_one
  have hreImpl := congrArg Complex.re hContDiffAt
  rw [ofReal_re, re_ofReal_mul, ← reCLM_apply, ← reCLM.circleAverage_comp_comm hint] at hreImpl
  suffices h : Real.pi * Real.circleAverage (reCLM ∘ fun z => continuousLinearMapConjCLE D z * z) 0 1 ≤ 0 by linarith
  apply mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le
  apply Real.circleAverage_mono_on_of_le_circle
  · exact (reCLM.continuous.comp_continuousOn hcont).circleIntegrable zero_le_one
  · intro z hz
    rw [abs_one] at hz
    have hminImpl : ∀ w ∈ closedBall (0 : ℂ) 1, D z ≤ D w := by
      intro w hw
      rw [hzeroImpl z hz]
      rcases (mem_closedBall.1 hw).lt_or_eq with h | h
      · exact hpos w (mem_ball.2 h)
      · exact (hzeroImpl w (mem_sphere.2 h)).ge
    have := fderivNonpos_2 (hD z (sphere_subset_closedBall hz)) hz hminImpl
    simp only [Function.comp_apply, reCLM_apply, mulEqFderiv_2]
    linarith

private theorem fderivIdentity_7 {u w : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (hw : ContDiffAt ℝ 2 w z) :
    fderivInProof (fun x => u x - w x) z 1 = fderivInProof u z 1 - fderivInProof w z 1 := by
  have logHeightLeFinrank : fderiv ℝ (fun x => u x - w x) =ᶠ[𝓝 z] fderiv ℝ u - fderiv ℝ w := by
    filter_upwards [hu.eventually (by simp), hw.eventually (by simp)] with x tendstoAtTop_26 hwx
    exact fderiv_sub (tendstoAtTop_26.differentiableAt (by norm_num)) (hwx.differentiableAt (by norm_num))
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z := (contDiffAtFderiv_4 hu).differentiableAt (by norm_num)
  have hDistBound_9 : DifferentiableAt ℝ (fderiv ℝ w) z := (contDiffAtFderiv_4 hw).differentiableAt (by norm_num)
  unfold fderivInProof
  rw [logHeightLeFinrank.fderiv_eq, fderiv_sub hdu hDistBound_9]
  simp only [sub_apply]
  ring

private theorem integrableOnGtFderiv {u : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) :
    IntegrableOn (fun z => fderivInProof u z 1) (ball (0 : ℂ) 1) := by
  refine (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) ?_).mono_set ball_subset_closedBall
  intro z hz
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) z :=
    ((contDiffAtFderiv_4 (hu z hz)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have : ContinuousAt (fun x => fderivInProof u x 1) z := by
    unfold fderivInProof
    exact (((h2.clm_apply continuousAt_const).clm_apply continuousAt_const).add
      ((h2.clm_apply continuousAt_const).clm_apply continuousAt_const)).div_const 4
  exact this.continuousWithinAt

theorem ballBound (hG : ClosedBallContDiffAtCondition) {u w : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z)
    (hw : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 w z) (hle : ∀ z ∈ ball (0 : ℂ) 1, w z ≤ u z)
    (heq : ∀ z ∈ sphere (0 : ℂ) 1, u z = w z) :
    ∫ z in ball (0 : ℂ) 1, fderivInProof u z 1 ≤ ∫ z in ball (0 : ℂ) 1, fderivInProof w z 1 := by
  have h := ballNonpos hG (D := fun x => u x - w x) (fun z hz => (hu z hz).sub (hw z hz))
    (fun z hz => sub_nonneg.2 (hle z hz)) (fun z hz => sub_eq_zero.2 (heq z hz))
  rw [setIntegral_congr_fun measurableSet_ball
    (fun z hz => fderivIdentity_7 (hu z (ball_subset_closedBall hz)) (hw z (ball_subset_closedBall hz))),
    integral_sub (integrableOnGtFderiv hu) (integrableOnGtFderiv hw)] at h
  linarith

end Arithmetic.Hyperbolic.IsLocalMinOnHasFDerivWithinAtTheory
