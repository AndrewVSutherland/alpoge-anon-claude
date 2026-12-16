import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.TryCongrDeriv

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds.K

open Metric Set Module

noncomputable section

namespace IdealCondition

open NumberFieldIsCMCondition

theorem fderivEqStarRingEnd {f g : ℂ → ℂ} {f' g' z : ℂ} (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w * (starRingEnd ℂ) (g w)).re) z e =
      (f z * (starRingEnd ℂ) (g' * e) + (starRingEnd ℂ) (g z) * (f' * e)).re := by
  have b := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hg.complexToReal_fderiv
  have k := Complex.reCLM.hasFDerivAt.comp z (hf.complexToReal_fderiv.mul b)
  have e1 : (fun w => (f w * (starRingEnd ℂ) (g w)).re) =
      ⇑Complex.reCLM ∘ (f * ⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ g) := by
    funext w
    simp
  rw [e1, k.fderiv]
  simp

theorem fderivEqStarRingEnd_2 {f g : ℂ → ℂ} {f' g' z : ℂ} (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w * (starRingEnd ℂ) (g w)).im) z e =
      (f z * (starRingEnd ℂ) (g' * e) + (starRingEnd ℂ) (g z) * (f' * e)).im := by
  have b := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hg.complexToReal_fderiv
  have k := Complex.imCLM.hasFDerivAt.comp z (hf.complexToReal_fderiv.mul b)
  have e1 : (fun w => (f w * (starRingEnd ℂ) (g w)).im) =
      ⇑Complex.imCLM ∘ (f * ⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ g) := by
    funext w
    simp
  rw [e1, k.fderiv]
  simp

theorem mulLeStarRingEnd {g c d e : ℂ} (hgcImpl : g * c = 1) :
    2 * |(d * e * c).im| ≤ |(g * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (d * e)).re| +
      |(g * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (d * e)).im| := by
  set X := d * e * c
  have k : g * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (d * e) =
      g * (starRingEnd ℂ) c * (X - (starRingEnd ℂ) X) := by
    simp only [X, map_mul, map_neg, map_pow]
    linear_combination (-((starRingEnd ℂ) c * d * e)) * hgcImpl
  have n1 : ‖g‖ * ‖c‖ = 1 := by rw [← norm_mul, hgcImpl, norm_one]
  have n2Impl : ‖g * (starRingEnd ℂ) c * (X - (starRingEnd ℂ) X)‖ = 2 * |X.im| := by
    rw [norm_mul, norm_mul, Complex.norm_conj, n1, one_mul, Complex.sub_conj, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
  rw [k, ← n2Impl]
  exact Complex.norm_le_abs_re_add_abs_im _

theorem starRingEndEqNorm_2 {c d e : ℂ} :
    (c * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (-(d * c ^ 2) * e)).re =
      -2 * ‖c‖ ^ 2 * (d * e * c).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im, pow_two]
  ring

theorem hd1Impl (h0 : J0Impl) (a : ℂ) {z : ℂ} (hz : z ∈ JInvariantUnlikelyIntersections.HsInProof) (hn : univIdentity_2 z ≠ 0) :
    HasDerivAt (fun w => (w - a) * modularFormEta w * (mvPolynomialInProof_7 w * mvPolynomialInProof_7 w))
      (modularFormEta z * mvPolynomialInProof_7 z ^ 2 * (1 + (z - a) * continuousLinearMapUnivIdentity * (ePImpl z / 6 + 2 / 3 * (eRImpl z / eQImpl z)))) z := by
  obtain ⟨s0, -, -, -, morSubalgebraEndGt, -, -, -⟩ := h0.1 z hz
  have totalDegreeEqElim := hasDerivAtMvPolynomial h0 hz hn
  have k := (((hasDerivAt_id' z).sub_const a).fun_mul morSubalgebraEndGt).fun_mul (totalDegreeEqElim.fun_mul totalDegreeEqElim)
  refine k.congr_deriv ?_
  have q0 : eQImpl z ≠ 0 := by
    intro q
    apply hn
    simp [univIdentity_2, q]
  simp only [mvPolynomialInProof_7, univIdentity_2, continuousLinearMapInProof, rangeInclusion]
  field_simp
  ring

theorem hd2Impl (h0 : J0Impl) (a : ℂ) {z : ℂ} (hz : z ∈ JInvariantUnlikelyIntersections.HsInProof) (hn : univIdentity_2 z ≠ 0) :
    HasDerivAt (fun w => (w - a) * modularFormEta w * (rangeInclusion w - continuousLinearMapInProof w * mvPolynomialInProof_7 w))
      (modularFormEta z * (rangeInclusion z - continuousLinearMapInProof z * mvPolynomialInProof_7 z) + (z - a) * continuousLinearMapUnivIdentity * modularFormEta z ^ 2 *
        ((rangeInclusion z - continuousLinearMapInProof z * mvPolynomialInProof_7 z) ^ 2 / 12 + 720 * mvPolynomialInProof_7 z ^ 2)) z := by
  obtain ⟨s0, -, unfoldTransposeMul, -, morSubalgebraEndGt, -, d3, comapInProof, -⟩ := h0.1 z hz
  have totalDegreeEqElim := hasDerivAtMvPolynomial h0 hz hn
  have k := (((hasDerivAt_id' z).sub_const a).fun_mul morSubalgebraEndGt).fun_mul (comapInProof.fun_sub (d3.fun_mul totalDegreeEqElim))
  refine k.congr_deriv ?_
  have hc : univIdentity_2 z * mvPolynomialInProof_7 z = 1 := mul_inv_cancel₀ hn
  linear_combination ((z - a) * continuousLinearMapUnivIdentity * modularFormEta z ^ 2 * univIdentity_2 z * (-1 / 3 - 5 * (univIdentity_2 z * mvPolynomialInProof_7 z - 1) / 12)) * hc +
    ((z - a) * continuousLinearMapUnivIdentity * modularFormEta z ^ 2 * (5 / 12) * mvPolynomialInProof_7 z ^ 2) * unfoldTransposeMul

end IdealCondition

end

end ModularRelationBounds.K
