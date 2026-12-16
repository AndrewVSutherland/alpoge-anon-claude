import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.NormOfNatErr

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds.K

open Metric Set Module

noncomputable section

namespace IdealCondition

open NumberFieldIsCMCondition

theorem univIdentityEqExp (z : ℂ) (a : ℝ) :
    univIdentity_2 z * Complex.exp (continuousLinearMapUnivIdentity * a / 3) = primrecGtUnpair_2 z * Complex.exp (continuousLinearMapUnivIdentity * (a - z) / 3) := by
  have x1 : JInvariantUnlikelyIntersections.eeImpl (z / 6) ^ 2 = Complex.exp (continuousLinearMapUnivIdentity * z / 3) := by
    show Complex.exp (2 * Real.pi * Complex.I * (z / 6)) ^ 2 = Complex.exp (continuousLinearMapUnivIdentity * z / 3)
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [continuousLinearMapUnivIdentity]
    push_cast
    ring
  simp only [primrecGtUnpair_2]
  rw [x1, mul_assoc, ← Complex.exp_add]
  congr 2
  ring

theorem mulIdentity_1367 (z : ℂ) (a : ℝ) : (continuousLinearMapUnivIdentity * ((a : ℂ) - z) / 3).re = 2 * Real.pi * z.im / 3 ∧
    (continuousLinearMapUnivIdentity * ((a : ℂ) - z) / 3).im = 2 * Real.pi * (a - z.re) / 3 := by
  simp only [continuousLinearMapUnivIdentity]
  constructor <;> simp

theorem hreImpl (h0 : J0Impl) (a : ℝ) {z : ℂ} (h : 12 ≤ z.im) :
    |(univIdentity_2 z * Complex.exp (continuousLinearMapUnivIdentity * a / 3)).re -
        Real.exp (2 * Real.pi * z.im / 3) * Real.cos (2 * Real.pi * (a - z.re) / 3)| ≤
      Real.exp (2 * Real.pi * z.im / 3) / 100 ∧
    ‖univIdentity_2 z * Complex.exp (continuousLinearMapUnivIdentity * a / 3)‖ ≤ 101 / 100 * Real.exp (2 * Real.pi * z.im / 3) := by
  have p := normBoundInProof_44 h0 h
  obtain ⟨w1Impl, w2Impl⟩ := mulIdentity_1367 z a
  rw [univIdentityEqExp]
  set w := Complex.exp (continuousLinearMapUnivIdentity * ((a : ℂ) - z) / 3) with hw
  have minAnalyticAt : ‖w‖ = Real.exp (2 * Real.pi * z.im / 3) := by rw [hw, Complex.norm_exp, w1Impl]
  have castHomEqIffEq : w.re = Real.exp (2 * Real.pi * z.im / 3) * Real.cos (2 * Real.pi * (a - z.re) / 3) := by
    rw [hw, Complex.exp_re, w1Impl, w2Impl]
  have e : primrecGtUnpair_2 z * w = w + (primrecGtUnpair_2 z - 1) * w := by ring
  constructor
  · rw [e, Complex.add_re, castHomEqIffEq, add_sub_cancel_left]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, minAnalyticAt]
    have := mul_le_mul_of_nonneg_right p (Real.exp_pos (2 * Real.pi * z.im / 3)).le
    linarith
  · rw [norm_mul, minAnalyticAt]
    have := normLeAdd_2 p
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

theorem univIdentityPos (h0 : J0Impl) (a : ℝ) {z : ℂ} (hx : |z.re - a| ≤ 1 / 8) (hy : 20 ≤ z.im) :
    0 < (univIdentity_2 z * Complex.exp (continuousLinearMapUnivIdentity * a / 3)).re - 2 * Real.exp (8 * Real.pi) := by
  obtain ⟨k, -⟩ := hreImpl h0 a (show 12 ≤ z.im by linarith)
  set R := Real.exp (2 * Real.pi * z.im / 3) with hR
  set θ := 2 * Real.pi * (a - z.re) / 3 with hθ
  have p3Impl := Real.pi_gt_three
  have primrecGtPair := Real.pi_lt_d2
  have t2 : θ ^ 2 ≤ 1 / 10 := by
    have k1Impl : |a - z.re| ≤ 1 / 8 := by rw [abs_sub_comm]; exact hx
    have k2Impl : θ ^ 2 = (2 * Real.pi / 3) ^ 2 * (a - z.re) ^ 2 := by rw [hθ]; ring
    have k3 : (a - z.re) ^ 2 ≤ 1 / 64 := by
      have := sq_le_sq' (abs_le.1 k1Impl).1 (abs_le.1 k1Impl).2
      linarith
    have k4 : (2 * Real.pi / 3) ^ 2 ≤ 5 := by nlinarith
    rw [k2Impl]
    nlinarith
  have c : 1 / 2 ≤ Real.cos θ := by
    have := Real.one_sub_sq_div_two_le_cos (x := θ)
    linarith
  have intermediateFieldFrame : 0 < R := Real.exp_pos _
  have R1Impl : 17 * Real.exp (8 * Real.pi) ≤ R := by
    have a1 : 8 * Real.pi + 16 ≤ 2 * Real.pi * z.im / 3 := by nlinarith
    have a2 := Real.exp_le_exp.2 a1
    rw [Real.exp_add] at a2
    have a3 : (17 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
    have a4Impl := mul_le_mul_of_nonneg_left a3 (Real.exp_pos (8 * Real.pi)).le
    rw [← hR] at a2
    linarith
  have k2Impl := (abs_le.1 k).1
  have k3 := mul_le_mul_of_nonneg_left c intermediateFieldFrame.le
  have e8 := Real.exp_pos (8 * Real.pi)
  linarith

theorem cosIdentity_2 (t : ℝ) (ht : |t| = 1) : Real.cos (2 * Real.pi * t / 3) = -1 / 2 := by
  have c : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  rcases abs_eq (zero_le_one) |>.1 ht with h | h
  · rw [h, mul_one]; exact c
  · rw [h, show 2 * Real.pi * -1 / 3 = -(2 * Real.pi / 3) by ring, Real.cos_neg]; exact c

theorem matrixAckMembership (h0 : J0Impl) (a : ℝ) {z : ℂ} (hx : |z.re - a| ≤ 1) (hy : 12 ≤ z.im)
    (hp : 0 < (univIdentity_2 z * Complex.exp (continuousLinearMapUnivIdentity * a / 3)).re - 2 * Real.exp (8 * Real.pi)) :
    |z.re - a| < 1 ∧ 12 < z.im := by
  obtain ⟨k, topEquivFin⟩ := hreImpl h0 a hy
  have e8 := Real.exp_pos (8 * Real.pi)
  have intermediateFieldFrame := Real.exp_pos (2 * Real.pi * z.im / 3)
  constructor
  · by_contra q
    have q1Impl : |a - z.re| = 1 := by rw [abs_sub_comm]; linarith
    rw [cosIdentity_2 _ q1Impl] at k
    have := (abs_le.1 k).2
    linarith
  · by_contra q
    have q1Impl : z.im = 12 := by linarith
    have k2Impl := (Complex.re_le_norm _).trans topEquivFin
    rw [q1Impl, show 2 * Real.pi * 12 / 3 = 8 * Real.pi by ring] at k2Impl
    linarith

theorem univIdentityBound (h0 : J0Impl) {z : ℂ} (h : 12 ≤ z.im) :
    z.im ≤ (univIdentity_2 z).re * (univIdentity_2 z).re + (univIdentity_2 z).im * (univIdentity_2 z).im := by
  obtain ⟨-, -, -, hc, -, -, -, -, z2Impl, -⟩ := logHeightLeFinrank_2 h0 h
  obtain ⟨subalgebraInProof_4, EsImpl, normBoundInProof, -⟩ := ratFuncEqTop h0 h
  have e : (univIdentity_2 z).re * (univIdentity_2 z).re + (univIdentity_2 z).im * (univIdentity_2 z).im = ‖univIdentity_2 z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [e]
  have n1 : ‖univIdentity_2 z‖ * ‖mvPolynomialInProof_7 z‖ = 1 := by rw [← norm_mul, hc, norm_one]
  set E := ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖
  have powMemAddSubmonoid : z.im * ‖mvPolynomialInProof_7 z‖ ≤ 1 := by
    have k1Impl := mul_le_mul_of_nonneg_left z2Impl (show (0 : ℝ) ≤ z.im by linarith)
    have k2Impl : z.im * (13 / 10 * E ^ 2) = 13 / 10 * (z.im * E) * E := by ring
    have k3 := mul_le_mul normBoundInProof EsImpl subalgebraInProof_4.le (by norm_num)
    nlinarith
  have finCasesExacts : ‖mvPolynomialInProof_7 z‖ ≤ 1 := by
    have : (1 : ℝ) ≤ z.im := by linarith
    nlinarith [norm_nonneg (mvPolynomialInProof_7 z)]
  have g1 : 1 ≤ ‖univIdentity_2 z‖ := by nlinarith [norm_nonneg (univIdentity_2 z), norm_nonneg (mvPolynomialInProof_7 z)]
  have y1Impl : z.im ≤ ‖univIdentity_2 z‖ := by nlinarith [norm_nonneg (univIdentity_2 z), norm_nonneg (mvPolynomialInProof_7 z)]
  nlinarith

end IdealCondition

end

end ModularRelationBounds.K
