import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.Matrix

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds.K

open Metric Set Module

noncomputable section

namespace NumberFieldIsCMCondition

theorem sqrtBound (h0 : J0Impl) {z : ℂ} (h1 : 7 / 10 ≤ z.im) (h2 : z.im ≤ 21) :
    1 / 10 ^ 11 ≤ ‖modularFormEta z‖ ∧ ‖modularFormEta z‖ ≤ 2 ∧ ‖ePImpl z‖ ≤ 7 ∧ ‖univIdentity_2 z‖ ≤ 10 ^ 24 ∧ ‖continuousLinearMapInProof z‖ ≤ 10 ^ 36 ∧
      ‖rangeInclusion z‖ ≤ 10 ^ 12 := by
  obtain ⟨a1, a2, a3, a4Impl⟩ := h0.2 z h1
  have p3Impl := Real.pi_gt_three
  have primrecGtPair := Real.pi_lt_d4
  have q : ‖JInvariantUnlikelyIntersections.eeImpl z‖ ≤ 1 / 20 := by
    rw [normEqExp, Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have e4 : Real.exp 4 ≤ Real.exp (2 * Real.pi * z.im) := Real.exp_le_exp.2 (by nlinarith)
    have e1 : (5 / 2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
    rw [Real.exp_one_pow] at e1
    norm_num at e1
    linarith
  have t1 : ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ≤ 1 := by
    rw [normEqExp, Real.exp_le_one_iff]
    have : (z / 6).im = z.im / 6 := by simp
    rw [this]
    nlinarith
  have t2 : 1 / 3 ^ 22 ≤ ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ := by
    rw [normEqExp, Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (Real.exp_pos _)
    have : (z / 6).im = z.im / 6 := by simp
    rw [this]
    have e4 : Real.exp (2 * Real.pi * (z.im / 6)) ≤ Real.exp ((22 : ℕ) : ℝ) :=
      Real.exp_le_exp.2 (by push_cast; nlinarith)
    rw [← Real.exp_one_pow] at e4
    exact e4.trans (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 22)
  have t0 : JInvariantUnlikelyIntersections.eeImpl (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have mvPolynomialSubring : ‖modularFormEta z‖ = ‖modularFormEta z / JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ := by
    rw [← norm_mul, div_mul_cancel₀ _ t0]
  have b1Impl := normLeAdd_2 a4Impl
  have b2Impl := subLeNorm_2 a4Impl
  have s1 : 1 / 10 ^ 11 ≤ ‖modularFormEta z‖ := by
    rw [mvPolynomialSubring]
    calc (1 : ℝ) / 10 ^ 11 ≤ 1 / 2 * (1 / 3 ^ 22) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) t2 (by norm_num) (norm_nonneg _)
  have s2 : ‖modularFormEta z‖ ≤ 2 := by
    rw [mvPolynomialSubring]
    calc _ ≤ (2 : ℝ) * 1 := mul_le_mul (by linarith) t1 (norm_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  have s3Impl : ‖(modularFormEta z)⁻¹‖ ≤ 10 ^ 11 := by
    rw [norm_inv]
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [inv_eq_one_div]; exact s1)
  have P : ‖ePImpl z‖ ≤ 7 := by linarith [normLeAdd_2 a1]
  have Q : ‖eQImpl z‖ ≤ 100 := by linarith [normLeAdd_2 a2]
  have R : ‖eRImpl z‖ ≤ 1000 := by linarith [normLeAdd_2 a3]
  refine ⟨s1, s2, P, ?_, ?_, ?_⟩
  · rw [show univIdentity_2 z = eQImpl z * (modularFormEta z)⁻¹ * (modularFormEta z)⁻¹ by rw [univIdentity_2]; ring]
    exact (normLeMul_2 (normLeMul_2 Q s3Impl) s3Impl).trans (by norm_num)
  · rw [show continuousLinearMapInProof z = eRImpl z * (modularFormEta z)⁻¹ * (modularFormEta z)⁻¹ * (modularFormEta z)⁻¹ by rw [continuousLinearMapInProof]; ring]
    exact (normLeMul_2 (normLeMul_2 (normLeMul_2 R s3Impl) s3Impl) s3Impl).trans (by norm_num)
  · rw [show rangeInclusion z = ePImpl z * (modularFormEta z)⁻¹ by rw [rangeInclusion]; ring]
    exact (normLeMul_2 P s3Impl).trans (by norm_num)

theorem normLePow_2 {f : ℂ → ℂ} {z₀ z : ℂ} {M : ℝ} (hd : DifferentiableOn ℂ f (ball z₀ (1 / 20)))
    (hM : ∀ w ∈ ball z₀ (1 / 20), ‖f w‖ ≤ M) (hz : z ∈ closedBall z₀ (1 / 10 ^ 62)) :
    ‖f z - f z₀‖ ≤ 40 * M / 10 ^ 62 := by
  have m0 := hM z₀ (mem_ball_self (by norm_num))
  have k := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * M) hd (fun w hw => by
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (f w) (f z₀), hM w hw]) (closedBall_subset_ball (by norm_num) hz)
  rw [dist_eq_norm] at k
  have := mul_le_mul_of_nonneg_left (mem_closedBall.1 hz)
    (show 0 ≤ 2 * M / (1 / 20) by linarith [norm_nonneg (f z₀)])
  linarith

theorem chartImpl {x x' : ℂ → ℂ} {z₀ : ℂ} (hx : ∀ z ∈ ball z₀ (1 / 20), HasDerivAt x (x' z) z)
    (hd : DifferentiableOn ℂ x' (ball z₀ (1 / 20))) (hM : ∀ z ∈ ball z₀ (1 / 20), ‖x' z‖ ≤ 10 ^ 49)
    (hm : 1 / 10 ^ 11 ≤ ‖x' z₀‖) {z : ℂ} (hz : z ∈ closedBall z₀ (1 / 10 ^ 62)) :
    1 / 10 ^ 12 ≤ ‖x' z‖ ∧ ‖x z - x z₀‖ ≤ 10 ^ 49 * ‖z - z₀‖ ∧
      ∀ w ∈ closedBall z₀ (1 / 10 ^ 62), ‖z - w‖ ≤ 10 ^ 12 * ‖x z - x w‖ := by
  have constantCoeffEqAdd : closedBall z₀ (1 / 10 ^ 62) ⊆ ball z₀ (1 / 20) := closedBall_subset_ball (by norm_num)
  refine ⟨?_, ?_, fun w hw => ?_⟩
  · have := normLePow_2 hd hM hz
    have := norm_sub_norm_le (x' z₀) (x' z)
    rw [norm_sub_rev] at this
    linarith
  · exact (convex_ball z₀ (1 / 20)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hx w hw).hasDerivWithinAt) hM (mem_ball_self (by norm_num)) (constantCoeffEqAdd hz)
  · have k := (convex_closedBall z₀ (1 / 10 ^ 62)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v => x v - x' z₀ * v) (f' := fun v => x' v - x' z₀)
      (fun v hvImpl => ((hx v (constantCoeffEqAdd hvImpl)).fun_sub (hasDerivAt_const_mul (x' z₀))).hasDerivWithinAt)
      (fun v hvImpl => normLePow_2 hd hM hvImpl) hw hz
    have k2Impl := norm_sub_le (x z - x w) (x z - x' z₀ * z - (x w - x' z₀ * w))
    rw [show x z - x w - (x z - x' z₀ * z - (x w - x' z₀ * w)) = x' z₀ * (z - w) by ring, norm_mul] at k2Impl
    have := mul_le_mul_of_nonneg_right hm (norm_nonneg (z - w))
    linarith [norm_nonneg (z - w)]

theorem iteratedPreimage (h0 : J0Impl) (hd : NormedAddCommGroupNormedSpace_14) {z₀ : ℂ} (h1 : 3 / 4 ≤ z₀.im) (h2 : z₀.im ≤ 20) {x x' : ℂ → ℂ}
    (hx : ∀ z ∈ JInvariantUnlikelyIntersections.HsInProof, HasDerivAt x (x' z) z ∧ DifferentiableAt ℂ x' z)
    (hM : ∀ z : ℂ, 7 / 10 ≤ z.im → z.im ≤ 21 → ‖x' z‖ ≤ 10 ^ 49) (hm : 1 / 10 ^ 11 ≤ ‖x' z₀‖)
    (hp : ∀ U, AddSubmonoidNormedAddCommGroup (univIdentity_13 U) 1 x)
    (aMemB : ∀ U, InjOn x U → (∀ z ∈ U, x' z ≠ 0) →
      (InjOn univIdentity_2 U ∧ ∀ z ∈ U, continuousLinearMapInProof z ≠ 0) ∨ (InjOn continuousLinearMapInProof U ∧ ∀ z ∈ U, univIdentity_2 z ≠ 0)) :
    ∃ D, idealInProof_3 D ∧ ball z₀ (1 / 10 ^ 224) ⊆ D.U := by
  have constantCoeffEqAdd : closedBall z₀ (1 / 10 ^ 62) ⊆ ball z₀ (1 / 20) := closedBall_subset_ball (by norm_num)
  have im : ∀ z ∈ ball z₀ (1 / 20), 7 / 10 ≤ z.im ∧ z.im ≤ 21 := by
    intro z hz
    have := abs_le.1 ((Complex.abs_im_le_norm (z - z₀)).trans (mem_ball_iff_norm.1 hz).le)
    rw [Complex.sub_im] at this
    constructor <;> linarith
  have hc : ∀ z ∈ ball z₀ (1 / 20), z ∈ JInvariantUnlikelyIntersections.HsInProof := fun z hz => by
    show 0 < z.im
    linarith [(im z hz).1]
  have ch := fun z hz => chartImpl (z := z) (fun z hz => (hx z (hc z hz)).1)
    (fun z hz => (hx z (hc z hz)).2.differentiableWithinAt) (fun z hz => hM z (im z hz).1 (im z hz).2) hm hz
  let u : ℂ → ℂ := fun z => (x z - x z₀) * 10 ^ 74
  let h : ℂ → ℝ := fun z => 1 - ((u z).re * (u z).re + (u z).im * (u z).im)
  have nu : ∀ z, ‖u z‖ = ‖x z - x z₀‖ * 10 ^ 74 := fun z => by simp [u]
  have hh : ∀ z, 0 < h z ↔ ‖u z‖ < 1 := fun z => by
    simp only [h]
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sub_pos, sq_lt_one_iff₀ (norm_nonneg _)]
  have du : ∀ z ∈ JInvariantUnlikelyIntersections.HsInProof, HasDerivAt u (x' z * 10 ^ 74) z :=
    fun z hz => ((hx z hz).1.sub_const _).mul_const _
  have isUnitComap : ContinuousOn u (closedBall z₀ (1 / 10 ^ 62)) :=
    fun z hz => (du z (hc z (constantCoeffEqAdd hz))).continuousAt.continuousWithinAt
  have chh : ContinuousOn h (closedBall z₀ (1 / 10 ^ 62)) := by
    have a := Complex.continuous_re.comp_continuousOn isUnitComap
    have b := Complex.continuous_im.comp_continuousOn isUnitComap
    exact continuousOn_const.sub ((a.mul a).add (b.mul b))
  let U : Set ℂ := {z | z ∈ ball z₀ (1 / 10 ^ 62) ∧ 0 < h z}
  have hU : IsOpen U := idealMembership_2 isOpen_ball (chh.mono ball_subset_closedBall)
  have hClosedBallEqBallSubsetClosedBall : ∀ z ∈ U, z ∈ closedBall z₀ (1 / 10 ^ 62) := fun z hz => ball_subset_closedBall hz.1
  have pre : submoduleInProof_22 (univIdentity_13 U) 5 := by
    refine submoduleInProof_300 h0 hd hU (fun z hz => hc z (constantCoeffEqAdd (hClosedBallEqBallSubsetClosedBall z hz))) (aMemB U ?_ fun z hz => ?_)
    · intro z hz w hw e
      have := (ch z (hClosedBallEqBallSubsetClosedBall z hz)).2.2 w (hClosedBallEqBallSubsetClosedBall w hw)
      rw [e, sub_self, norm_zero, mul_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    · exact norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (ch z (hClosedBallEqBallSubsetClosedBall z hz)).1)
  have pu : AddSubmonoidNormedAddCommGroup (univIdentity_13 U) 1 u := algebraMapEqPolynomial (subGt_15 (hp U) (imCLMGt 1 _)) (imCLMGt 0 _)
  obtain ⟨pr, pi⟩ := addSubmonoidIff_2.1 pu
  have c := existsValuationSubringAlgebraMap (O := ball z₀ (1 / 10 ^ 62)) (nn := fun _ => 0) isClosed_closedBall ball_subset_closedBall chh
    continuousOn_const (fun z hz k => by
      have a := (ch z hz).2.2 z₀ (mem_closedBall_self (by norm_num))
      rw [hh, nu] at k
      rw [mem_ball_iff_norm]
      linarith) (fun R => isBounded_closedBall.subset fun z hz => hz.1)
  obtain ⟨D, hD, eD⟩ := fderivEqMul h0 hd pre (by norm_num) (h := h) (nn := fun _ => 0)
    (intermediateFieldGt (coeffEqSupport 2 1) ((pr.mul pr).add (pi.mul pi))) (coeffEqSupport 2 0) (fun z hz => hz.2) (fun _ => le_rfl) c (by
    refine ⟨fun _ => rangeInclusion z₀, fun _ => 1, fun _ => 1, z₀, ![fun z => (u z).re, fun z => (u z).im, fun _ => 0],
      imCLMGt 2 _, imCLMGt 2 _, imCLMGt 2 _, differentiableOn_const _, differentiableOn_const _, ?_, fun z hz => ?_⟩
    · intro i
      fin_cases i
      exacts [pr.mono (by norm_num), pi.mono (by norm_num), coeffEqSupport 2 0]
    have subringInProof_19 := constantCoeffEqAdd (hClosedBallEqBallSubsetClosedBall z hz)
    obtain ⟨-, s2, P, G2, -, dEqAdd⟩ := sqrtBound h0 (im z subringInProof_19).1 (im z subringInProof_19).2
    obtain ⟨-, -, -, -, morSubalgebraEndGt, -, -, comapInProof, -⟩ := h0.1 z (hc z subringInProof_19)
    have r1 : ‖rangeInclusion z - rangeInclusion z₀‖ ≤ 1 / 2 := (normLePow_2
      (fun w hw => (h0.1 w (hc w hw)).2.2.2.2.2.2.2.1.differentiableAt.differentiableWithinAt)
      (fun w hw => (sqrtBound h0 (im w hw).1 (im w hw).2).2.2.2.2.2) (hClosedBallEqBallSubsetClosedBall z hz)).trans (by norm_num)
    have u1 := ((hh z).1 hz.2).le
    have z1Impl : ‖z - z₀‖ ≤ 1 / 20 := (mem_ball_iff_norm.1 subringInProof_19).le
    have o : ‖(1 : ℂ)‖ ≤ 1 := by simp
    refine ⟨by simp, by rw [mul_one]; linarith, ?_, (normLeMul_2 (normLeMul_2 z1Impl s2) o).trans (by norm_num), fun e => ?_⟩
    · intro i
      fin_cases i
      exacts [(Complex.abs_re_le_norm _).trans u1, (Complex.abs_im_le_norm _).trans u1, by simp]
    have mvPolynomialInProof := ((hasDerivAt_id' z).sub_const z₀).fun_mul morSubalgebraEndGt
    have k1Impl := (mvPolynomialInProof.mul_const 1).deriv
    have k2Impl := (mvPolynomialInProof.fun_mul (comapInProof.sub_const (rangeInclusion z₀))).deriv
    have mulLePow_4 : ‖modularFormEta z * rangeInclusion z / 6‖ ≤ 2 * 10 ^ 12 := by
      have := normLeMul_2 s2 dEqAdd
      rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
    have hNeInProof_7 : ‖-(rangeInclusion z ^ 2 + univIdentity_2 z) / 12‖ ≤ 10 ^ 24 := by
      have := addLeMax_4 (normLeMul_2 dEqAdd dEqAdd) G2
      rw [norm_div, norm_neg, sq]; simp only [Complex.norm_ofNat]; linarith
    have b0Impl := addLeMax_4 (normLeMul_2 o s2) (normLeMul_2 z1Impl (normLeMul_2 (normLeMul_2 normBoundInProof_20 s2) mulLePow_4))
    have b1Impl := normLeMul_2 b0Impl o
    have b2Impl := addLeMax_4 (normLeMul_2 b0Impl r1) (normLeMul_2 (normLeMul_2 z1Impl s2) (normLeMul_2 (normLeMul_2 normBoundInProof_20 s2) hNeInProof_7))
    rw [← k1Impl] at b1Impl
    rw [← k2Impl] at b2Impl
    have b3Impl : |(continuousLinearMapUnivIdentity * ePImpl z / 6 * e).im| ≤ 9 * ‖e‖ := by
      refine (Complex.abs_im_le_norm _).trans (normLeMul_2 ?_ le_rfl)
      have := normLeMul_2 normBoundInProof_20 P
      rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
    have b4Impl : 10 ^ 62 * ‖e‖ ≤ ‖x' z * 10 ^ 74 * e‖ := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := (ch z (hClosedBallEqBallSubsetClosedBall z hz)).1
      simp only [norm_pow, Complex.norm_ofNat]
      linarith
    have pointSubmoduleLePow := Complex.norm_le_abs_re_add_abs_im (x' z * 10 ^ 74 * e)
    rw [← adjoinIffSubmodule (du z (hc z subringInProof_19)), ← fderivEqMul_2 (du z (hc z subringInProof_19))] at pointSubmoduleLePow
    have phiInProof := mul_le_mul_of_nonneg_right (add_le_add b1Impl b2Impl) (norm_nonneg e)
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [abs_nonneg (fderiv ℝ (fun _ : ℂ => (0 : ℝ)) z e), norm_nonneg e])
  refine ⟨D, hD, fun z hz => ?_⟩
  rw [eD]
  have subringInProof_19 : z ∈ ball z₀ (1 / 10 ^ 62) := ball_subset_ball (by norm_num) hz
  refine ⟨subringInProof_19, ?_⟩
  have := (ch z (ball_subset_closedBall subringInProof_19)).2.1
  have := mem_ball_iff_norm.1 hz
  rw [hh, nu]
  linarith

end NumberFieldIsCMCondition

open NumberFieldIsCMCondition in
theorem submoduleMatrix_131 : J0Impl → submoduleMatrix_9 → NormedAddCommGroupNormedSpace_14 → NumberFieldIsCMCondition := by
  intro h0 _ hd z₀ h1 h2
  obtain ⟨s1, -⟩ := sqrtBound h0 (z := z₀) (by linarith) (by linarith)
  have existsSubalgebraIsAlgebraic : 6 * (1 / 10 ^ 11) ≤ ‖continuousLinearMapUnivIdentity‖ * ‖modularFormEta z₀‖ := mul_le_mul normBoundInProof_38 s1 (by norm_num) (norm_nonneg _)
  by_cases k : 1 ≤ ‖continuousLinearMapInProof z₀‖
  · refine iteratedPreimage h0 hd h1 h2 (x := univIdentity_2) (x' := fun z => continuousLinearMapUnivIdentity * modularFormEta z * (-continuousLinearMapInProof z / 3)) (fun z hz => ?_)
      (fun z a b => ?_) ?_ subInProof_7 fun U hi hn => Or.inl ⟨hi, fun z hz e => hn z hz (by simp [e])⟩
    · obtain ⟨-, -, -, -, morSubalgebraEndGt, d2, d3, -⟩ := h0.1 z hz
      exact ⟨d2, (morSubalgebraEndGt.differentiableAt.const_mul _).fun_mul (d3.differentiableAt.fun_neg.div_const _)⟩
    · obtain ⟨-, s2, -, -, MvPolynomialIdealCondition, -⟩ := sqrtBound h0 a b
      have : ‖-continuousLinearMapInProof z / 3‖ ≤ 10 ^ 36 := by
        rw [norm_div, norm_neg]; simp only [Complex.norm_ofNat]; linarith
      exact (normLeMul_2 (normLeMul_2 normBoundInProof_20 s2) this).trans (by norm_num)
    · simp only [norm_mul, norm_div, norm_neg, Complex.norm_ofNat]
      nlinarith
  · have k2Impl : 1 ≤ ‖univIdentity_2 z₀‖ := by
      by_contra k2Impl
      push Not at k k2Impl
      have unfoldTransposeMul := (h0.1 z₀ (by show 0 < z₀.im; linarith)).2.2.1
      have a := norm_sub_le (univIdentity_2 z₀ ^ 3) (continuousLinearMapInProof z₀ ^ 2)
      rw [unfoldTransposeMul, norm_pow, norm_pow] at a
      simp only [Complex.norm_ofNat] at a
      linarith [pow_le_one₀ (n := 3) (norm_nonneg _) k2Impl.le, pow_le_one₀ (n := 2) (norm_nonneg _) k.le]
    refine iteratedPreimage h0 hd h1 h2 (x := continuousLinearMapInProof) (x' := fun z => continuousLinearMapUnivIdentity * modularFormEta z * (-univIdentity_2 z ^ 2 / 2)) (fun z hz => ?_)
      (fun z a b => ?_) ?_ p3Impl fun U hi hn => Or.inr ⟨hi, fun z hz e => hn z hz (by simp [e])⟩
    · obtain ⟨-, -, -, -, morSubalgebraEndGt, d2, d3, -⟩ := h0.1 z hz
      exact ⟨d3, (morSubalgebraEndGt.differentiableAt.const_mul _).fun_mul
        ((d2.differentiableAt.fun_pow 2).fun_neg.div_const _)⟩
    · obtain ⟨-, s2, -, G2, -⟩ := sqrtBound h0 a b
      have : ‖-univIdentity_2 z ^ 2 / 2‖ ≤ 10 ^ 48 / 2 := by
        have := normLeMul_2 G2 G2
        rw [norm_div, norm_neg, sq]; simp only [Complex.norm_ofNat]; linarith
      exact (normLeMul_2 (normLeMul_2 normBoundInProof_20 s2) this).trans (by norm_num)
    · have := one_le_pow₀ (n := 2) k2Impl
      simp only [norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_ofNat]
      nlinarith

end

end ModularRelationBounds.K
