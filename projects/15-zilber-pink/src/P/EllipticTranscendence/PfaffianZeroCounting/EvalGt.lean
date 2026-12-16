import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.LogHeightLeFinrank

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds.K

open Metric Set Module

noncomputable section

namespace IdealCondition

open NumberFieldIsCMCondition

theorem ratFuncEqTop (h0 : J0Impl) {z : ℂ} (h1 : 12 ≤ z.im) :
    0 < ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ∧ ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ≤ 1 / 10 ^ 5 ∧ z.im * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ≤ 1 / 72 ∧
    16 / 25 * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 4 ≤ ‖mvPolynomialInProof_7 z‖ ^ 2 ∧ ‖mvPolynomialInProof_7 z‖ ^ 2 ≤ 169 / 100 * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 4 ∧
    ‖mvPolynomialInProof_7 z‖ ^ 2 ≤ 1 ∧ ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 6 ≤ 1 / 10 ^ 9 * ‖mvPolynomialInProof_7 z‖ ^ 2 ∧
    ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 6 ≤ 1 / 10 ^ 5 * ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 5 ∧ ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 2 ≤ 1 / 10 ^ 10 ∧
    ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ ^ 4 ≤ 1 / 10 ^ 20 := by
  obtain ⟨-, -, -, -, -, -, -, z1Impl, z2Impl, -⟩ := logHeightLeFinrank_2 h0 h1
  have EsImpl := normLePow_16 h1
  have normBoundInProof := normBoundInProof h1
  set E := ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ with hE
  have subalgebraInProof_4 : 0 < E := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have E2 : E ^ 2 ≤ 1 / 10 ^ 10 := by
    have := pow_le_pow_left₀ subalgebraInProof_4.le EsImpl 2
    norm_num at this ⊢
    linarith
  have SubPairwiseCondition : E ^ 4 ≤ 1 / 10 ^ 20 := by
    have := pow_le_pow_left₀ subalgebraInProof_4.le EsImpl 4
    norm_num at this ⊢
    linarith
  have nlImpl : 16 / 25 * E ^ 4 ≤ ‖mvPolynomialInProof_7 z‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) z1Impl 2
    rw [mul_pow, ← pow_mul] at this
    norm_num at this ⊢
    linarith
  have closedBallMembership : ‖mvPolynomialInProof_7 z‖ ^ 2 ≤ 169 / 100 * E ^ 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) z2Impl 2
    rw [mul_pow, ← pow_mul] at this
    norm_num at this ⊢
    linarith
  have SubgroupSubgroupOfCarrier : E ^ 6 ≤ 1 / 10 ^ 9 * ‖mvPolynomialInProof_7 z‖ ^ 2 := by
    have e6 : E ^ 6 = E ^ 2 * E ^ 4 := by ring
    have k := mul_le_mul_of_nonneg_right E2 (by positivity : (0 : ℝ) ≤ E ^ 4)
    have hPowIdentity_756 : 0 ≤ E ^ 4 := by positivity
    linarith
  have hPowEqBy_266 : E ^ 6 ≤ 1 / 10 ^ 5 * E ^ 5 := by
    have e6 : E ^ 6 = E * E ^ 5 := by ring
    have := mul_le_mul_of_nonneg_right EsImpl (by positivity : (0 : ℝ) ≤ E ^ 5)
    linarith
  exact ⟨subalgebraInProof_4, EsImpl, normBoundInProof, nlImpl, closedBallMembership, by linarith, SubgroupSubgroupOfCarrier, hPowEqBy_266, E2, SubPairwiseCondition⟩

theorem matrixInProof_62 (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) : ‖z - (a : ℂ)‖ ≤ 1 + z.im := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  rw [abs_of_pos (show 0 < z.im by linarith)]
  linarith

theorem rangeInclusionLtMvPolynomial (h0 : J0Impl) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖(rangeInclusion z - continuousLinearMapInProof z * mvPolynomialInProof_7 z) * (univIdentity_2 z * univIdentity_2 z)‖ < 1 ∧ ‖(z - a) * modularFormEta z * (mvPolynomialInProof_7 z * mvPolynomialInProof_7 z)‖ ≤ 1 / 4 := by
  obtain ⟨s0, q0, g0Impl, hc, hsg, s1, s2, z1Impl, z2Impl, a1, dl, pb⟩ := logHeightLeFinrank_2 h0 h1
  obtain ⟨subalgebraInProof_4, EsImpl, normBoundInProof, nlImpl, closedBallMembership, n1, SubgroupSubgroupOfCarrier, hPowEqBy_266, E2, SubPairwiseCondition⟩ := ratFuncEqTop h0 h1
  have subringInProof_19 := matrixInProof_62 a h1 h2
  set E := ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ with hE
  have n0 : 0 ≤ ‖mvPolynomialInProof_7 z‖ ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have p1 : ‖(rangeInclusion z - continuousLinearMapInProof z * mvPolynomialInProof_7 z) * (univIdentity_2 z * univIdentity_2 z)‖ * (‖modularFormEta z‖ * ‖mvPolynomialInProof_7 z‖ ^ 2) =
        ‖modularFormEta z * (rangeInclusion z - continuousLinearMapInProof z * mvPolynomialInProof_7 z)‖ := by
      rw [← norm_pow, ← norm_mul, ← norm_mul]
      congr 1
      linear_combination (modularFormEta z * (rangeInclusion z - continuousLinearMapInProof z * mvPolynomialInProof_7 z) * (univIdentity_2 z * mvPolynomialInProof_7 z + 1)) * hc
    have m1 : 576 / 1000 * E ^ 5 ≤ ‖modularFormEta z‖ * ‖mvPolynomialInProof_7 z‖ ^ 2 := by
      have := mul_le_mul s1 nlImpl (by positivity) (norm_nonneg _)
      have e5 : 9 / 10 * E * (16 / 25 * E ^ 4) = 576 / 1000 * E ^ 5 := by ring
      linarith
    have FullCondition : 0 < E ^ 5 := by positivity
    by_contra k
    push Not at k
    have := mul_le_mul_of_nonneg_right k (by positivity : (0 : ℝ) ≤ ‖modularFormEta z‖ * ‖mvPolynomialInProof_7 z‖ ^ 2)
    linarith
  · have p2 : ‖(z - a) * modularFormEta z * (mvPolynomialInProof_7 z * mvPolynomialInProof_7 z)‖ = ‖z - (a : ℂ)‖ * ‖modularFormEta z‖ * ‖mvPolynomialInProof_7 z‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, sq]
    rw [p2]
    have k1Impl : ‖z - (a : ℂ)‖ * ‖modularFormEta z‖ ≤ (1 + z.im) * (11 / 10 * E) :=
      mul_le_mul subringInProof_19 s2 (norm_nonneg _) (by linarith)
    have k2Impl : (1 + z.im) * (11 / 10 * E) ≤ 1 := by nlinarith
    have k3 := mul_le_mul (k1Impl.trans k2Impl) (closedBallMembership.trans (show 169 / 100 * E ^ 4 ≤ 1 / 4 by linarith)) n0
      (by norm_num)
    linarith

theorem evalGt_4 (h0 : J0Impl) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖modularFormEta z * mvPolynomialInProof_7 z ^ 2 * (1 + (z - a) * continuousLinearMapUnivIdentity * (ePImpl z / 6 + 2 / 3 * (eRImpl z / eQImpl z)))‖ ≤ ‖mvPolynomialInProof_7 z‖ ^ 2 / 10 := by
  obtain ⟨s0, q0, g0Impl, hc, hsg, s1, s2, z1Impl, z2Impl, a1, dl, pb⟩ := logHeightLeFinrank_2 h0 h1
  obtain ⟨subalgebraInProof_4, EsImpl, normBoundInProof, nlImpl, closedBallMembership, n1, SubgroupSubgroupOfCarrier, hPowEqBy_266, E2, SubPairwiseCondition⟩ := ratFuncEqTop h0 h1
  have subringInProof_19 := matrixInProof_62 a h1 h2
  set E := ‖JInvariantUnlikelyIntersections.eeImpl (z / 6)‖ with hE
  have n0 : 0 ≤ ‖mvPolynomialInProof_7 z‖ ^ 2 := by positivity
  have submoduleIffSubalgebra := normBoundInProof_20
  have hMap_63 : E ^ 6 ≤ 1 / 10 ^ 9 := by nlinarith
  have m : ‖ePImpl z / 6 + 2 / 3 * (eRImpl z / eQImpl z)‖ ≤ 5 / 6 + 1 / 10 ^ 6 := by
    refine (norm_add_le _ _).trans ?_
    have k : ‖2 / 3 * (eRImpl z / eQImpl z)‖ = 2 / 3 * ‖eRImpl z / eQImpl z‖ := by
      rw [norm_mul]
      simp only [norm_div, Complex.norm_ofNat]
    rw [k, norm_div]
    simp only [Complex.norm_ofNat]
    have p1 := normLeAdd_2 a1
    have p2 := normLeAdd_2 dl
    linarith
  have B1Impl : ‖1 + (z - a) * continuousLinearMapUnivIdentity * (ePImpl z / 6 + 2 / 3 * (eRImpl z / eQImpl z))‖ ≤ 1 + (1 + z.im) * (584 / 100) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_mul]
    have k := mul_le_mul (mul_le_mul subringInProof_19 submoduleIffSubalgebra (norm_nonneg _) (by linarith)) m (norm_nonneg _) (by positivity)
    have k2Impl : (1 + z.im) * 7 * (5 / 6 + 1 / 10 ^ 6) ≤ (1 + z.im) * (584 / 100) := by nlinarith
    linarith
  rw [norm_mul, norm_mul, norm_pow]
  have k1Impl := mul_le_mul s2 B1Impl (norm_nonneg _) (by positivity)
  have k2Impl : 11 / 10 * E * (1 + (1 + z.im) * (584 / 100)) ≤ 1 / 10 := by nlinarith
  have k3 := mul_le_mul_of_nonneg_left (k1Impl.trans k2Impl) n0
  linarith

end IdealCondition

end

end ModularRelationBounds.K
