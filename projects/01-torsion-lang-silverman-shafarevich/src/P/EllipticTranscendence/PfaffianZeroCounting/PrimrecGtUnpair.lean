import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.IteratedPreimage2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds.K

open Metric Set Module

noncomputable section

namespace IdealCondition

open NumberFieldIsCMCondition

theorem idealConditionEq (z : ℂ) : (z / 6).im = z.im / 6 := by simp

theorem normIdentity_78 (z : ℂ) : ‖JInvariantUnlikelyIntersections.eeImpl z‖ = ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 6 := by
  rw [normEqExp, normEqExp, ← Real.exp_nat_mul, idealConditionEq]
  congr 1
  push_cast
  ring

theorem normLePow_16 {z : ℂ} (h : 12 ≤ z.im) : ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ≤ 1 / 10 ^ 5 := by
  rw [normEqExp, Real.exp_neg, inv_eq_one_div, idealConditionEq]
  apply one_div_le_one_div_of_le (by norm_num)
  have e1 : Real.exp 12 ≤ Real.exp (2 * Real.pi * (z.im / 6)) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
  have e2 : (27 / 10 : ℝ) ^ 12 ≤ Real.exp 1 ^ 12 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 12
  rw [Real.exp_one_pow] at e2
  have e3Impl : ((12 : ℕ) : ℝ) = 12 := by norm_num
  rw [e3Impl] at e2
  have e4 : (10 : ℝ) ^ 5 ≤ (27 / 10) ^ 12 := by norm_num
  linarith

theorem normBoundInProof {z : ℂ} (h : 12 ≤ z.im) : z.im * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ≤ 1 / 72 := by
  have y0Impl : (0 : ℝ) ≤ z.im := by linarith
  have e1 : ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ≤ Real.exp (-z.im) := by
    rw [normEqExp, idealConditionEq]
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
  have e2 := Real.pow_div_factorial_le_exp z.im y0Impl 4
  have f : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [f] at e2
  have e3Impl : Real.exp (-z.im) * Real.exp z.im = 1 := by rw [← Real.exp_add]; simp
  have p := Real.exp_pos (-z.im)
  have k : z.im ^ 4 * Real.exp (-z.im) ≤ 24 := by
    have a := mul_le_mul_of_nonneg_left e2 p.le
    have b : z.im ^ 4 * Real.exp (-z.im) = 24 * (Real.exp (-z.im) * (z.im ^ 4 / 24)) := by ring
    rw [b]
    nlinarith
  have hRLeY : (1728 : ℝ) ≤ z.im ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 12) h 3
    norm_num at this
    linarith
  have k2Impl : z.im * Real.exp (-z.im) ≤ 1 / 72 := by
    have a := mul_le_mul_of_nonneg_left hRLeY (mul_nonneg y0Impl p.le)
    nlinarith
  have := mul_le_mul_of_nonneg_left e1 y0Impl
  linarith

theorem evalMemMul (h0 : J0Impl) {z : ℂ} (h : 12 ≤ z.im) :
    ‖ePImpl z - 1‖ ≤ 120 * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 6 ∧ ‖eQImpl z - 1‖ ≤ 1200 * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 6 ∧
    ‖eRImpl z - 1‖ ≤ 2520 * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 6 ∧ 9 / 10 * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ≤ ‖modularFormEta z‖ ∧
    ‖modularFormEta z‖ ≤ 11 / 10 * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ∧ ‖modularFormEta z / JInvariantUnlikelyIntersections.eeImpl (z / 6) - 1‖ ≤ 10 * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 6 := by
  obtain ⟨a1, a2, a3, a4Impl⟩ := h0.2 z (by linarith)
  rw [normIdentity_78] at a1 a2 a3 a4Impl
  have subalgebraInProof_4 := norm_nonneg (JInvariantUnlikelyIntersections.eeImpl (z / 6))
  have q : 10 * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 6 ≤ 1 / 10 := by
    have := pow_le_pow_left₀ subalgebraInProof_4 (normLePow_16 h) 6
    norm_num at this
    linarith
  have t0 : JInvariantUnlikelyIntersections.eeImpl (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have mvPolynomialSubring : ‖modularFormEta z‖ = ‖modularFormEta z / JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ := by
    rw [← norm_mul, div_mul_cancel₀ _ t0]
  have b1Impl := normLeAdd_2 a4Impl
  have b2Impl := subLeNorm_2 a4Impl
  refine ⟨a1, a2, a3, ?_, ?_, a4Impl⟩
  · rw [mvPolynomialSubring]; exact mul_le_mul_of_nonneg_right (by linarith) subalgebraInProof_4
  · rw [mvPolynomialSubring]; exact mul_le_mul_of_nonneg_right (by linarith) subalgebraInProof_4

theorem normLePow_10 {z : ℂ} (h : 12 ≤ z.im) : ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 6 ≤ 1 / 10 ^ 30 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (normLePow_16 h) 6
  norm_num at this ⊢
  linarith

def primrecGtUnpair_2 (z : ℂ) : ℂ := univIdentity_2 z * JInvariantUnlikelyIntersections.eeImpl (z / 6) ^ 2

theorem hasDerivAtGtMul (z : ℂ) : HasDerivAt (fun w => JInvariantUnlikelyIntersections.eeImpl (w / 6)) (JInvariantUnlikelyIntersections.eeImpl (z / 6) * (continuousLinearMapUnivIdentity / 6)) z := by
  have k : HasDerivAt (fun w => JInvariantUnlikelyIntersections.eeImpl (w / 6)) (Complex.exp (continuousLinearMapUnivIdentity * (z / 6)) * (continuousLinearMapUnivIdentity * (1 / 6))) z :=
    (((hasDerivAt_id z).div_const (6 : ℂ)).const_mul continuousLinearMapUnivIdentity).cexp
  exact k.congr_deriv (by rw [show Complex.exp (continuousLinearMapUnivIdentity * (z / 6)) = JInvariantUnlikelyIntersections.eeImpl (z / 6) from rfl]; ring)

theorem normBoundInProof_44 (h0 : J0Impl) {z : ℂ} (h : 12 ≤ z.im) : ‖primrecGtUnpair_2 z - 1‖ ≤ 1 / 100 := by
  obtain ⟨-, a2, -, s1, -, a4Impl⟩ := evalMemMul h0 h
  have q := normLePow_10 h
  have t0 : JInvariantUnlikelyIntersections.eeImpl (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have E1Impl : 0 < ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ := norm_pos_iff.2 t0
  have s0 : modularFormEta z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) s1)
  set s := modularFormEta z / JInvariantUnlikelyIntersections.eeImpl (z / 6) with hs
  have sl := subLeNorm_2 a4Impl
  have sh := normLeAdd_2 a4Impl
  have hSNeDivNeZero : s ≠ 0 := div_ne_zero s0 t0
  have e : primrecGtUnpair_2 z - 1 = (eQImpl z - 1 - (s - 1) * (s + 1)) / s ^ 2 := by
    simp only [primrecGtUnpair_2, univIdentity_2, hs]
    field_simp
    ring
  rw [e, norm_div, norm_pow]
  have n1 : ‖s + 1‖ ≤ 3 := by
    have := norm_add_le (s - 1) 2
    rw [show s - 1 + 2 = s + 1 by ring] at this
    simp only [Complex.norm_ofNat] at this
    linarith
  have n2Impl : ‖eQImpl z - 1 - (s - 1) * (s + 1)‖ ≤ 1230 * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 6 := by
    have := norm_sub_le (eQImpl z - 1) ((s - 1) * (s + 1))
    rw [norm_mul] at this
    nlinarith [norm_nonneg (s - 1), norm_nonneg (s + 1)]
  have toNNRealSubmodule : (81 / 100 : ℝ) ≤ ‖s‖ ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem hasDerivAtUnivIdentity (h0 : J0Impl) {z : ℂ} (hz : z ∈ JInvariantUnlikelyIntersections.HsInProof) :
    HasDerivAt primrecGtUnpair_2 (continuousLinearMapUnivIdentity / 3 * JInvariantUnlikelyIntersections.eeImpl (z / 6) ^ 2 * (univIdentity_2 z - modularFormEta z * continuousLinearMapInProof z)) z := by
  obtain ⟨-, -, -, -, -, d2, -⟩ := h0.1 z hz
  have k := d2.mul ((hasDerivAtGtMul z).pow 2)
  refine k.congr_deriv ?_
  simp only [Nat.cast_ofNat, Pi.pow_apply]
  ring

theorem univIdentityLePow (h0 : J0Impl) {z : ℂ} (h : 12 ≤ z.im) :
    ‖continuousLinearMapUnivIdentity / 3 * JInvariantUnlikelyIntersections.eeImpl (z / 6) ^ 2 * (univIdentity_2 z - modularFormEta z * continuousLinearMapInProof z)‖ ≤ 1 / 10 ^ 20 := by
  obtain ⟨-, a2, a3, s1, -, a4Impl⟩ := evalMemMul h0 h
  have q := normLePow_10 h
  have t0 : JInvariantUnlikelyIntersections.eeImpl (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have E1Impl : 0 < ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ := norm_pos_iff.2 t0
  have s0 : modularFormEta z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) s1)
  set s := modularFormEta z / JInvariantUnlikelyIntersections.eeImpl (z / 6) with hs
  have sl := subLeNorm_2 a4Impl
  have hSNeDivNeZero : s ≠ 0 := div_ne_zero s0 t0
  have e : continuousLinearMapUnivIdentity / 3 * JInvariantUnlikelyIntersections.eeImpl (z / 6) ^ 2 * (univIdentity_2 z - modularFormEta z * continuousLinearMapInProof z) = continuousLinearMapUnivIdentity / 3 * ((eQImpl z - 1) - (eRImpl z - 1)) / s ^ 2 := by
    simp only [univIdentity_2, continuousLinearMapInProof, hs]
    field_simp
    ring
  rw [e, norm_div, norm_mul, norm_pow, norm_div]
  simp only [Complex.norm_ofNat]
  have n2Impl : ‖(eQImpl z - 1) - (eRImpl z - 1)‖ ≤ 3720 * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 6 :=
    (norm_sub_le _ _).trans (by linarith)
  have toNNRealSubmodule : (81 / 100 : ℝ) ≤ ‖s‖ ^ 2 := by nlinarith
  have t := normBoundInProof_20
  rw [div_le_iff₀ (by linarith)]
  have := mul_le_mul t n2Impl (norm_nonneg _) (by linarith [norm_nonneg continuousLinearMapUnivIdentity])
  nlinarith [norm_nonneg ((eQImpl z - 1) - (eRImpl z - 1))]

end IdealCondition

end

end ModularRelationBounds.K
