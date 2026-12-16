import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.EvalGt

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds.K

open Metric Set Module

noncomputable section

namespace IdealCondition

open NumberFieldIsCMCondition

theorem evalGt_3 (h0 : J0Impl) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖modularFormEta z * (rangeInclusion z - continuousLinearMapInProof z * mvPolynomialInProof_7 z) + (z - a) * continuousLinearMapUnivIdentity * modularFormEta z ^ 2 *
      ((rangeInclusion z - continuousLinearMapInProof z * mvPolynomialInProof_7 z) ^ 2 / 12 + 720 * mvPolynomialInProof_7 z ^ 2)‖ ≤ ‖mvPolynomialInProof_7 z‖ ^ 2 / 1000 := by
  obtain ⟨s0, q0, g0Impl, hc, hsg, s1, s2, z1Impl, z2Impl, a1, dl, pb⟩ := logHeightLeFinrank_2 h0 h1
  obtain ⟨subalgebraInProof_4, EsImpl, normBoundInProof, nlImpl, closedBallMembership, n1, SubgroupSubgroupOfCarrier, hPowEqBy_266, E2, SubPairwiseCondition⟩ := ratFuncEqTop h0 h1
  have subringInProof_19 := matrixInProof_62 a h1 h2
  have e2 : modularFormEta z * (rangeInclusion z - continuousLinearMapInProof z * mvPolynomialInProof_7 z) + (z - a) * continuousLinearMapUnivIdentity * modularFormEta z ^ 2 *
      ((rangeInclusion z - continuousLinearMapInProof z * mvPolynomialInProof_7 z) ^ 2 / 12 + 720 * mvPolynomialInProof_7 z ^ 2) = modularFormEta z * (rangeInclusion z - continuousLinearMapInProof z * mvPolynomialInProof_7 z) +
      (z - a) * continuousLinearMapUnivIdentity * ((modularFormEta z * (rangeInclusion z - continuousLinearMapInProof z * mvPolynomialInProof_7 z)) ^ 2 / 12 + 720 * (modularFormEta z * mvPolynomialInProof_7 z) ^ 2) := by ring
  rw [e2]
  set P := modularFormEta z * (rangeInclusion z - continuousLinearMapInProof z * mvPolynomialInProof_7 z) with hP
  set E := ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ with hE
  set n := ‖mvPolynomialInProof_7 z‖ ^ 2 with hn
  have n0 : 0 ≤ n := by positivity
  have submoduleIffSubalgebra := normBoundInProof_20
  have FullCondition : 0 ≤ E ^ 5 := by positivity
  have pp : ‖P‖ ≤ E ^ 5 := by linarith
  have pp2 : ‖P‖ ^ 2 ≤ E ^ 10 := by
    have := pow_le_pow_left₀ (norm_nonneg _) pp 2
    rw [← pow_mul] at this
    exact this
  have subNeZero : E ^ 10 ≤ E ^ 2 * n := by
    have k1Impl := mul_le_mul_of_nonneg_left SubPairwiseCondition (by positivity : (0 : ℝ) ≤ E ^ 6)
    have k2Impl := mul_le_mul_of_nonneg_left nlImpl (by positivity : (0 : ℝ) ≤ E ^ 2)
    have x1 : E ^ 10 = E ^ 6 * E ^ 4 := by ring
    have x2Impl : E ^ 2 * (16 / 25 * E ^ 4) = 16 / 25 * E ^ 6 := by ring
    have E6 : 0 ≤ E ^ 6 := by positivity
    linarith
  have containsSpecialLinearLeSelfAdd : ‖modularFormEta z‖ ^ 2 * n ≤ 121 / 100 * E ^ 2 * n := by
    have := pow_le_pow_left₀ (norm_nonneg _) s2 2
    have k := mul_le_mul_of_nonneg_right this n0
    rw [mul_pow] at k
    norm_num at k ⊢
    linarith
  have i1Impl : ‖P ^ 2 / 12 + 720 * (modularFormEta z * mvPolynomialInProof_7 z) ^ 2‖ ≤ 873 * E ^ 2 * n := by
    refine (norm_add_le _ _).trans ?_
    have k : ‖720 * (modularFormEta z * mvPolynomialInProof_7 z) ^ 2‖ = 720 * (‖modularFormEta z‖ ^ 2 * n) := by
      rw [norm_mul, norm_pow, norm_mul, mul_pow, hn]
      simp
    rw [k, norm_div, norm_pow]
    simp only [Complex.norm_ofNat]
    have hPowIdentity_513 : 0 ≤ E ^ 2 * n := by positivity
    linarith
  have w2Impl : (1 + z.im) * E ^ 2 ≤ 14 / 10 ^ 8 := by
    have x : (1 + z.im) * E ^ 2 = E * E + (z.im * E) * E := by ring
    have k1Impl := mul_le_mul_of_nonneg_right EsImpl subalgebraInProof_4.le
    have k2Impl := mul_le_mul normBoundInProof EsImpl subalgebraInProof_4.le (by norm_num)
    linarith
  have k := mul_le_mul (mul_le_mul subringInProof_19 submoduleIffSubalgebra (norm_nonneg _) (by linarith)) i1Impl (norm_nonneg _) (by positivity)
  have k5 : (1 + z.im) * 7 * (873 * E ^ 2 * n) ≤ 6111 * (14 / 10 ^ 8) * n := by
    have x : (1 + z.im) * 7 * (873 * E ^ 2 * n) = 6111 * ((1 + z.im) * E ^ 2) * n := by ring
    rw [x]
    exact mul_le_mul_of_nonneg_right (by linarith) n0
  have k6 : ‖P + (z - a) * continuousLinearMapUnivIdentity * (P ^ 2 / 12 + 720 * (modularFormEta z * mvPolynomialInProof_7 z) ^ 2)‖ ≤
      ‖P‖ + ‖z - (a : ℂ)‖ * ‖continuousLinearMapUnivIdentity‖ * ‖P ^ 2 / 12 + 720 * (modularFormEta z * mvPolynomialInProof_7 z) ^ 2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul ((z - (a : ℂ)) * continuousLinearMapUnivIdentity), norm_mul (z - (a : ℂ)) continuousLinearMapUnivIdentity]
  linarith

theorem addImAbsAddLe (h0 : J0Impl) {z : ℂ} (h1 : 12 ≤ z.im) (e : ℂ) :
    |(continuousLinearMapUnivIdentity * ePImpl z / 6 * e).im| ≤ 105 / 100 * |e.re| + 140 * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 6 * ‖e‖ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, a1, -, -⟩ := logHeightLeFinrank_2 h0 h1
  have e1 : continuousLinearMapUnivIdentity * ePImpl z / 6 * e = continuousLinearMapUnivIdentity / 6 * e + continuousLinearMapUnivIdentity * (ePImpl z - 1) / 6 * e := by ring
  rw [e1, Complex.add_im]
  refine (abs_add_le _ _).trans ?_
  rw [(iNotMem_2 e).2.2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 3)]
  have k2Impl : |(continuousLinearMapUnivIdentity * (ePImpl z - 1) / 6 * e).im| ≤ ‖continuousLinearMapUnivIdentity‖ * ‖ePImpl z - 1‖ / 6 * ‖e‖ := by
    refine (Complex.abs_im_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_div, norm_mul]
    simp
  have k3 : ‖continuousLinearMapUnivIdentity‖ * ‖ePImpl z - 1‖ ≤ 7 * (120 * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 6) :=
    mul_le_mul normBoundInProof_20 a1 (norm_nonneg _) (by norm_num)
  have k4 := mul_le_mul_of_nonneg_right k3 (norm_nonneg e)
  have p : Real.pi / 3 ≤ 105 / 100 := by linarith [Real.pi_lt_d2]
  have k5 := mul_le_mul_of_nonneg_right p (abs_nonneg e.re)
  linarith

theorem mulLeMvPolynomial_3 (h0 : J0Impl) {z : ℂ} (h1 : 12 ≤ z.im) (e : ℂ) :
    2 * |e.re| ≤ |(continuousLinearMapUnivIdentity * modularFormEta z * (-continuousLinearMapInProof z / 3) * e * mvPolynomialInProof_7 z).im| +
        7 / 3 * (3800 * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 6) * ‖e‖ ∧
      2 * |e.im| ≤ |(continuousLinearMapUnivIdentity * modularFormEta z * (-continuousLinearMapInProof z / 3) * e * mvPolynomialInProof_7 z).re| +
        7 / 3 * (3800 * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 6) * ‖e‖ := by
  obtain ⟨-, -, -, -, hsg, -, -, -, -, -, dl, -⟩ := logHeightLeFinrank_2 h0 h1
  have hX : continuousLinearMapUnivIdentity * modularFormEta z * (-continuousLinearMapInProof z / 3) * e * mvPolynomialInProof_7 z =
      -(continuousLinearMapUnivIdentity / 3) * e + -(continuousLinearMapUnivIdentity / 3) * ((eRImpl z / eQImpl z - 1) * e) := by
    linear_combination (-(continuousLinearMapUnivIdentity / 3) * e) * hsg
  rw [hX]
  set u := -(continuousLinearMapUnivIdentity / 3) * ((eRImpl z / eQImpl z - 1) * e) with hu
  have err : ‖u‖ ≤ 7 / 3 * (3800 * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 6) * ‖e‖ := by
    rw [hu, norm_mul, norm_mul, norm_neg, norm_div]
    simp only [Complex.norm_ofNat]
    have k1Impl := mul_le_mul normBoundInProof_20 dl (norm_nonneg _) (by norm_num)
    have k2Impl := mul_le_mul_of_nonneg_right k1Impl (norm_nonneg e)
    linarith
  have p2 : 2 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_gt_three]
  constructor
  · have k : -(2 * Real.pi / 3) * e.re = (-(continuousLinearMapUnivIdentity / 3) * e + u).im + -u.im := by
      rw [Complex.add_im, (iNotMem_2 e).1]
      ring
    have k2Impl : |-(2 * Real.pi / 3) * e.re| ≤ |(-(continuousLinearMapUnivIdentity / 3) * e + u).im| + |u.im| := by
      rw [k]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / 3)] at k2Impl
    have := mul_le_mul_of_nonneg_right p2 (abs_nonneg e.re)
    have := (Complex.abs_im_le_norm u).trans err
    linarith
  · have k : 2 * Real.pi / 3 * e.im = (-(continuousLinearMapUnivIdentity / 3) * e + u).re + -u.re := by
      rw [Complex.add_re, (iNotMem_2 e).2.1]
      ring
    have k2Impl : |2 * Real.pi / 3 * e.im| ≤ |(-(continuousLinearMapUnivIdentity / 3) * e + u).re| + |u.re| := by
      rw [k]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / 3)] at k2Impl
    have := mul_le_mul_of_nonneg_right p2 (abs_nonneg e.im)
    have := (Complex.abs_re_le_norm u).trans err
    linarith

theorem condImpl (h0 : J0Impl) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖(rangeInclusion z - continuousLinearMapInProof z * mvPolynomialInProof_7 z) * (univIdentity_2 z * univIdentity_2 z)‖ < 1 ∧ ‖(z - a) * modularFormEta z * (mvPolynomialInProof_7 z * mvPolynomialInProof_7 z)‖ ≤ 1 / 4 ∧
    ∀ e : ℂ, |(continuousLinearMapUnivIdentity * ePImpl z / 6 * e).im| +
      4 * (‖deriv (fun w => (w - a) * modularFormEta w * (mvPolynomialInProof_7 w * mvPolynomialInProof_7 w)) z‖ +
        ‖deriv (fun w => (w - a) * modularFormEta w * (rangeInclusion w - continuousLinearMapInProof w * mvPolynomialInProof_7 w)) z‖) * ‖e‖ ≤
      2 * |(continuousLinearMapUnivIdentity * modularFormEta z * (-continuousLinearMapInProof z / 3) * e * mvPolynomialInProof_7 z).im| +
        2 * ‖mvPolynomialInProof_7 z‖ ^ 2 * |(continuousLinearMapUnivIdentity * modularFormEta z * (-continuousLinearMapInProof z / 3) * e * mvPolynomialInProof_7 z).re| := by
  obtain ⟨c1, c2⟩ := rangeInclusionLtMvPolynomial h0 a h1 h2
  refine ⟨c1, c2, fun e => ?_⟩
  obtain ⟨-, -, g0Impl, -⟩ := logHeightLeFinrank_2 h0 h1
  obtain ⟨-, -, -, -, -, n1, SubgroupSubgroupOfCarrier, -⟩ := ratFuncEqTop h0 h1
  have hz : z ∈ JInvariantUnlikelyIntersections.HsInProof := show 0 < z.im by linarith
  rw [(hd1Impl h0 (a : ℂ) hz g0Impl).deriv, (hd2Impl h0 (a : ℂ) hz g0Impl).deriv]
  have b1Impl := evalGt_4 h0 a h1 h2
  have b2Impl := evalGt_3 h0 a h1 h2
  have bL := addImAbsAddLe h0 h1 e
  obtain ⟨xiImpl, ofRealMulVec⟩ := mulLeMvPolynomial_3 h0 h1 e
  set E := ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ with hE
  set n := ‖mvPolynomialInProof_7 z‖ ^ 2 with hn
  set kkImpl := 7 / 3 * (3800 * E ^ 6) with hkkImpl
  have inlInr_2 : 0 ≤ ‖e‖ := norm_nonneg _
  have hAB : ‖e‖ ≤ |e.re| + |e.im| := Complex.norm_le_abs_re_add_abs_im e
  have n0 : 0 ≤ n := by positivity
  have detNeZero_20 : 0 ≤ kkImpl := by positivity
  have mulIdentity_16 : n * kkImpl ≤ kkImpl := mul_le_of_le_one_left detNeZero_20 n1
  have hc : 140 * E ^ 6 + 4 * (n / 10 + n / 1000) + 2 * kkImpl + 2 * (n * kkImpl) ≤ 41 / 100 * n := by
    rw [hkkImpl] at mulIdentity_16 ⊢
    linarith
  have cardInProof_126 := mul_le_mul hc hAB inlInr_2 (by positivity)
  have hnA : n * |e.re| ≤ |e.re| := mul_le_of_le_one_left (abs_nonneg _) n1
  have hnB : 0 ≤ n * |e.im| := by positivity
  have hd := mul_le_mul_of_nonneg_right (add_le_add b1Impl b2Impl) inlInr_2
  have x1 := mul_le_mul_of_nonneg_left ofRealMulVec (by positivity : (0 : ℝ) ≤ 2 * n)
  have A0Impl := abs_nonneg e.re
  linarith

end IdealCondition

end

end ModularRelationBounds.K
