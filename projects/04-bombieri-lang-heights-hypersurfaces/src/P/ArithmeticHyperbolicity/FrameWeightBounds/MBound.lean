import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.CircleAverageMonoOnOfLeCircleOneImTheory

open ComplexConjugate

private theorem addEqPow_73 (D : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (x y : ℝ) :
    D (x • (1 : ℂ) + y • I) (x • (1 : ℂ) + y • I) =
      x ^ 2 * D 1 1 + x * y * (D 1 I + D I 1) + y ^ 2 * D I I := by
  simp only [map_add, map_smul, smul_eq_mul, add_apply, smul_apply]
  ring

theorem fderivIdentity_134 {u : ℂ → ℝ} {z : ℂ} (c : ℂ) : fderivInProof u z c = ‖c‖ ^ 2 * fderivInProof u z 1 := by
  set D := fderiv ℝ (fderiv ℝ u) z
  have hc : c.re • (1 : ℂ) + c.im • I = c := by apply Complex.ext <;> simp
  have hIc : (-c.im) • (1 : ℂ) + c.re • I = I • c := by apply Complex.ext <;> simp
  have h0 : (1 : ℝ) • (1 : ℂ) + (0 : ℝ) • I = 1 := by simp
  have h1 : (0 : ℝ) • (1 : ℂ) + (1 : ℝ) • I = I • (1 : ℂ) := by simp
  have e1 := addEqPow_73 D c.re c.im
  have e2 := addEqPow_73 D (-c.im) c.re
  have e3Impl := addEqPow_73 D 1 0
  have e4 := addEqPow_73 D 0 1
  rw [hc] at e1
  rw [hIc] at e2
  rw [h0] at e3Impl
  rw [h1] at e4
  simp only [fderivInProof]
  rw [e1, e2, e3Impl, e4, Complex.sq_norm, Complex.normSq_apply]
  ring

private def conjInProof_96 (a z : ℂ) : ℂ := (z + a) / (1 + conj a * z)

private theorem conjNeZero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 1 + conj a * z ≠ 0 := by
  intro h
  have h' : conj a * z = -1 := by linear_combination h
  have h'' := congrArg norm h'
  simp only [norm_mul, Complex.norm_conj, norm_neg, norm_one] at h''
  have : ‖a‖ * ‖z‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg a)
  linarith

private theorem conjIdentity_28 {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖conjInProof_96 a z‖ ^ 2 - 1 = (‖z‖ ^ 2 - 1) * (1 - ‖a‖ ^ 2) / ‖1 + conj a * z‖ ^ 2 := by
  have hd := conjNeZero ha hz
  have hd' : ‖1 + conj a * z‖ ^ 2 ≠ 0 := by positivity
  rw [conjInProof_96, norm_div, div_pow, eq_div_iff hd', sub_mul, div_mul_cancel₀ _ hd']
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

private theorem conjLeOne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : ‖conjInProof_96 a z‖ ≤ 1 := by
  have h := conjIdentity_28 ha hz
  have hnum : (‖z‖ ^ 2 - 1) * (1 - ‖a‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg a])
  have : ‖conjInProof_96 a z‖ ^ 2 - 1 ≤ 0 := h ▸ div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  nlinarith [norm_nonneg (conjInProof_96 a z)]

private theorem conjLtOne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖conjInProof_96 a z‖ < 1 := by
  have h := conjIdentity_28 ha hz.le
  have hd := conjNeZero ha hz.le
  have hnum : (‖z‖ ^ 2 - 1) * (1 - ‖a‖ ^ 2) < 0 :=
    mul_neg_of_neg_of_pos (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg a])
  have hpos : 0 < ‖1 + conj a * z‖ ^ 2 := by positivity
  have : ‖conjInProof_96 a z‖ ^ 2 - 1 < 0 := h ▸ div_neg_of_neg_of_pos hnum hpos
  nlinarith [norm_nonneg (conjInProof_96 a z)]

private theorem conjEqOne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) : ‖conjInProof_96 a z‖ = 1 := by
  have h := conjIdentity_28 ha hz.le
  rw [hz] at h
  have h2 : ‖conjInProof_96 a z‖ ^ 2 = 1 ^ 2 := by
    have : (1 ^ 2 - 1 : ℝ) * (1 - ‖a‖ ^ 2) / ‖1 + conj a * z‖ ^ 2 = 0 := by simp
    linarith
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h2

private theorem analyticAtConj {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : AnalyticAt ℂ (conjInProof_96 a) z := by
  have h1 : AnalyticAt ℂ (fun w : ℂ => w + a) z := analyticAt_id.add analyticAt_const
  have h2 : AnalyticAt ℂ (fun w : ℂ => 1 + conj a * w) z := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  exact h1.div h2 (conjNeZero ha hz)

theorem mBound_9 (hL : SpaceContDiffAtCondition) (hG : ClosedBallContDiffAtCondition) {u : ℂ → ℝ} {M : ℝ}
    (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) (hBallMembership_4 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ fderivInProof u z 1)
    (hM : ∀ z ∈ sphere (0 : ℂ) 1, u z ≤ M) : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≤ M := by
  intro a matrixIdentity_56
  rw [mem_closedBall_zero_iff] at matrixIdentity_56
  rcases matrixIdentity_56.lt_or_eq with ha | ha
  swap
  · exact hM a (mem_sphere_zero_iff_norm.2 ha)
  set φ := conjInProof_96 a with hφ
  have hmapImpl : ∀ z ∈ closedBall (0 : ℂ) 1, φ z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 (conjLeOne ha (mem_closedBall_zero_iff.1 hz))
  have submoduleMatrix_8 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (u ∘ φ) z := fun z hz =>
    (hu (φ z) (hmapImpl z hz)).comp z
      ((analyticAtConj ha (mem_closedBall_zero_iff.1 hz)).contDiffAt.restrict_scalars ℝ)
  have hSubmoduleMatrixIdentity_81 := hG.1 (u ∘ φ) submoduleMatrix_8
  have hint : 0 ≤ ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * fderivInProof (u ∘ φ) z 1 := by
    refine setIntegral_nonneg measurableSet_ball fun z hz => ?_
    have hz' := mem_ball_zero_iff.1 hz
    have hzC : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have differentiableOnEqExp : 0 ≤ -Real.log ‖z‖ := neg_nonneg.2 (Real.log_nonpos (norm_nonneg z) hz'.le)
    have hcomp : fderivInProof (u ∘ φ) z 1 = fderivInProof u (φ z) (fderiv ℂ φ z 1) :=
      hL.2.1 ℂ ℂ u φ z 1 (hu (φ z) (hmapImpl z hzC)) (analyticAtConj ha hz'.le)
    have hlev : 0 ≤ fderivInProof (u ∘ φ) z 1 := by
      rw [hcomp, fderivIdentity_134]
      exact mul_nonneg (by positivity)
        (hBallMembership_4 (φ z) (mem_ball_zero_iff.2 (conjLtOne ha hz')))
    have : 0 ≤ 2 / Real.pi := by positivity
    positivity
  have encardEuclideanGeometry : Real.circleAverage (u ∘ φ) 0 1 ≤ M := by
    refine Real.circleAverage_mono_on_of_le_circle ?_ ?_
    · exact ContinuousOn.circleIntegrable zero_le_one fun z hz =>
        (submoduleMatrix_8 z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
    · intro z hz
      rw [abs_one] at hz
      exact hM (φ z) (mem_sphere_zero_iff_norm.2
        (conjEqOne ha (mem_sphere_zero_iff_norm.1 hz)))
  have h0 : (u ∘ φ) 0 = u a := by simp [hφ, conjInProof_96]
  linarith

end Arithmetic.Hyperbolic.CircleAverageMonoOnOfLeCircleOneImTheory
