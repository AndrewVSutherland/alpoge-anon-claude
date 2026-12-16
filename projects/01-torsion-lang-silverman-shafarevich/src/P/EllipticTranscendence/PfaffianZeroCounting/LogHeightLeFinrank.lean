import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.ComplexToRealFderivStarRingEnd

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds.K

open Metric Set Module

noncomputable section

namespace IdealCondition

open NumberFieldIsCMCondition

theorem iNotMem_2 (e : ℂ) : (-(continuousLinearMapUnivIdentity / 3) * e).im = -(2 * Real.pi / 3) * e.re ∧
    (-(continuousLinearMapUnivIdentity / 3) * e).re = 2 * Real.pi / 3 * e.im ∧ (continuousLinearMapUnivIdentity / 6 * e).im = Real.pi / 3 * e.re := by
  simp only [continuousLinearMapUnivIdentity]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> first | ring1 | (ring_nf; simp)

theorem logHeightLeFinrank_2 (h0 : J0Impl) {z : ℂ} (h : 12 ≤ z.im) :
    modularFormEta z ≠ 0 ∧ eQImpl z ≠ 0 ∧ univIdentity_2 z ≠ 0 ∧ univIdentity_2 z * mvPolynomialInProof_7 z = 1 ∧ modularFormEta z * continuousLinearMapInProof z * mvPolynomialInProof_7 z = eRImpl z / eQImpl z ∧
    9 / 10 * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ≤ ‖modularFormEta z‖ ∧ ‖modularFormEta z‖ ≤ 11 / 10 * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ∧
    4 / 5 * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 2 ≤ ‖mvPolynomialInProof_7 z‖ ∧ ‖mvPolynomialInProof_7 z‖ ≤ 13 / 10 * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 2 ∧
    ‖ePImpl z - 1‖ ≤ 120 * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 6 ∧ ‖eRImpl z / eQImpl z - 1‖ ≤ 3800 * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 6 ∧
    ‖modularFormEta z * (rangeInclusion z - continuousLinearMapInProof z * mvPolynomialInProof_7 z)‖ ≤ 4000 * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 6 := by
  obtain ⟨a1, a2, a3, s1, s2, -⟩ := evalMemMul h0 h
  have q := normLePow_10 h
  set E := ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ with hE
  have subalgebraInProof_4 : 0 < E := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have s0 : modularFormEta z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) s1)
  have LatticeSubmoduleCondition : 0 ≤ E ^ 6 := by positivity
  have ql := subLeNorm_2 a2
  have subringMonomial := normLeAdd_2 a2
  have hCanonicalHeightsIdentity_2 : 99 / 100 ≤ ‖eQImpl z‖ := by linarith
  have hNormIdentity_30 : ‖eQImpl z‖ ≤ 101 / 100 := by linarith
  have quantitativeInProof_4 : 0 < ‖eQImpl z‖ := by linarith
  have q0 : eQImpl z ≠ 0 := norm_pos_iff.1 quantitativeInProof_4
  have g0Impl : univIdentity_2 z ≠ 0 := div_ne_zero q0 (pow_ne_zero 2 s0)
  have hc : univIdentity_2 z * mvPolynomialInProof_7 z = 1 := mul_inv_cancel₀ g0Impl
  have isAlgebraicIff : mvPolynomialInProof_7 z = modularFormEta z ^ 2 / eQImpl z := by simp only [mvPolynomialInProof_7, univIdentity_2, inv_div]
  have hsg : modularFormEta z * continuousLinearMapInProof z * mvPolynomialInProof_7 z = eRImpl z / eQImpl z := by
    rw [isAlgebraicIff]
    simp only [continuousLinearMapInProof]
    field_simp
  have nz : ‖mvPolynomialInProof_7 z‖ = ‖modularFormEta z‖ ^ 2 / ‖eQImpl z‖ := by rw [isAlgebraicIff, norm_div, norm_pow]
  have d : ‖eRImpl z / eQImpl z - 1‖ ≤ 3800 * E ^ 6 := by
    have e1 : eRImpl z / eQImpl z - 1 = ((eRImpl z - 1) - (eQImpl z - 1)) / eQImpl z := by field_simp; ring
    rw [e1, norm_div, div_le_iff₀ quantitativeInProof_4]
    have := norm_sub_le (eRImpl z - 1) (eQImpl z - 1)
    have := mul_le_mul_of_nonneg_left hCanonicalHeightsIdentity_2 (by positivity : (0 : ℝ) ≤ 3800 * E ^ 6)
    linarith
  have hP : modularFormEta z * (rangeInclusion z - continuousLinearMapInProof z * mvPolynomialInProof_7 z) = ePImpl z - eRImpl z / eQImpl z := by
    rw [mul_sub, ← mul_assoc, hsg]
    simp only [rangeInclusion]
    field_simp
  have sl2 := pow_le_pow_left₀ (by positivity) s1 2
  have mulMemSubmodule_3 := pow_le_pow_left₀ (by positivity) s2 2
  rw [mul_pow] at sl2 mulMemSubmodule_3
  norm_num at sl2 mulMemSubmodule_3
  refine ⟨s0, q0, g0Impl, hc, hsg, s1, s2, ?_, ?_, a1, d, ?_⟩
  · rw [nz, le_div_iff₀ quantitativeInProof_4]
    have := mul_le_mul_of_nonneg_left hNormIdentity_30 (by positivity : (0 : ℝ) ≤ 4 / 5 * E ^ 2)
    linarith
  · rw [nz, div_le_iff₀ quantitativeInProof_4]
    have := mul_le_mul_of_nonneg_left hCanonicalHeightsIdentity_2 (by positivity : (0 : ℝ) ≤ 13 / 10 * E ^ 2)
    linarith
  · rw [hP]
    have := norm_sub_le (ePImpl z - 1) (eRImpl z / eQImpl z - 1)
    rw [show ePImpl z - 1 - (eRImpl z / eQImpl z - 1) = ePImpl z - eRImpl z / eQImpl z by ring] at this
    linarith

end IdealCondition

end

end ModularRelationBounds.K
