import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.PrimrecGtUnpair

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds.K

open Metric Set Module

noncomputable section

namespace IdealCondition

open NumberFieldIsCMCondition

theorem valueNeZero_411 (h0 : J0Impl) {z : ℂ} (h : 12 ≤ z.im) : primrecGtUnpair_2 z ≠ 0 := by
  intro e
  have := normBoundInProof_44 h0 h
  rw [e, zero_sub, norm_neg, norm_one] at this
  norm_num at this

theorem inj (h0 : J0Impl) {z w : ℂ} (hz : 12 < z.im) (hw : 12 < w.im) (hr : |z.re - w.re| < 2)
    (e : univIdentity_2 z = univIdentity_2 w) : z = w := by
  have cS : Convex ℝ {c : ℂ | 12 < c.im} := convex_halfSpace_im_gt 12
  have mvPolynomialDistinct_12 : ‖primrecGtUnpair_2 w - primrecGtUnpair_2 z‖ ≤ 1 / 10 ^ 20 * ‖w - z‖ :=
    cS.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun c => continuousLinearMapUnivIdentity / 3 * JInvariantUnlikelyIntersections.eeImpl (c / 6) ^ 2 * (univIdentity_2 c - modularFormEta c * continuousLinearMapInProof c))
      (fun c hc => (hasDerivAtUnivIdentity h0 (show 0 < c.im by have : 12 < c.im := hc; linarith)).hasDerivWithinAt)
      (fun c hc => univIdentityLePow h0 (le_of_lt hc)) hz hw
  have primrecGtEncode := normBoundInProof_44 h0 hz.le
  have finrankEqSubmodule := normBoundInProof_44 h0 hw.le
  have hTry := valueNeZero_411 h0 hz.le
  have oneIdentity_29 := valueNeZero_411 h0 hw.le
  have g0Impl : univIdentity_2 z ≠ 0 := by
    intro k
    apply hTry
    simp [primrecGtUnpair_2, k]
  have x1 : ∀ c, JInvariantUnlikelyIntersections.eeImpl (c / 6) ^ 2 = Complex.exp (continuousLinearMapUnivIdentity * c / 3) := fun c => by
    show Complex.exp (2 * Real.pi * Complex.I * (c / 6)) ^ 2 = Complex.exp (continuousLinearMapUnivIdentity * c / 3)
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [continuousLinearMapUnivIdentity]
    push_cast
    ring
  have key : Complex.exp (continuousLinearMapUnivIdentity * (w - z) / 3) = primrecGtUnpair_2 w / primrecGtUnpair_2 z := by
    rw [show continuousLinearMapUnivIdentity * (w - z) / 3 = continuousLinearMapUnivIdentity * w / 3 - continuousLinearMapUnivIdentity * z / 3 by ring, Complex.exp_sub, ← x1, ← x1]
    simp only [primrecGtUnpair_2]
    rw [← e, mul_div_mul_left _ _ g0Impl]
  have hNormIdentity_33 : (99 / 100 : ℝ) ≤ ‖primrecGtUnpair_2 z‖ := by linarith [subLeNorm_2 primrecGtEncode]
  set η := primrecGtUnpair_2 w / primrecGtUnpair_2 z - 1 with hη
  have hFieldSimpIdentity_4 : η = (primrecGtUnpair_2 w - primrecGtUnpair_2 z) / primrecGtUnpair_2 z := by rw [hη]; field_simp
  have hOneBound_26 : ‖η‖ ≤ 1 / 2 := by
    rw [hFieldSimpIdentity_4, norm_div, div_le_iff₀ (by linarith)]
    have := norm_sub_le (primrecGtUnpair_2 w - 1) (primrecGtUnpair_2 z - 1)
    rw [show primrecGtUnpair_2 w - 1 - (primrecGtUnpair_2 z - 1) = primrecGtUnpair_2 w - primrecGtUnpair_2 z by ring] at this
    linarith
  have hNormEqBy : ‖η‖ ≤ 2 / 10 ^ 20 * ‖w - z‖ := by
    rw [hFieldSimpIdentity_4, norm_div, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (w - z)]
  have hvImpl : ‖Complex.log (1 + η)‖ ≤ 3 / 2 * ‖η‖ := Complex.norm_log_one_add_half_le_self hOneBound_26
  have ev : Complex.exp (Complex.log (1 + η)) = 1 + η := Complex.exp_log (by
    rw [hη, add_sub_cancel]; exact div_ne_zero oneIdentity_29 hTry)
  have euImpl : Complex.exp (continuousLinearMapUnivIdentity * (w - z) / 3) = Complex.exp (Complex.log (1 + η)) := by
    rw [key, ev, hη]; ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 euImpl
  set v := Complex.log (1 + η)
  have starEqSub : (continuousLinearMapUnivIdentity * (w - z) / 3).im = 2 * Real.pi * (w.re - z.re) / 3 := by
    simp [continuousLinearMapUnivIdentity]
    try ring
  have hAddIdentity_449 : (v + n * (2 * Real.pi * Complex.I)).im = v.im + 2 * Real.pi * n := by
    simp
    try ring
  have h1 : 2 * Real.pi * (w.re - z.re) / 3 = v.im + 2 * Real.pi * n := by rw [← starEqSub, ← hAddIdentity_449, hn]
  have hAbsImLeNormIdentity_3 : |v.im| ≤ 3 / 4 := (Complex.abs_im_le_norm v).trans (by linarith)
  have p3Impl := Real.pi_gt_three
  have k1Impl : |(n : ℝ) - (w.re - z.re) / 3| ≤ 1 / 8 := by
    have a : |2 * Real.pi * ((n : ℝ) - (w.re - z.re) / 3)| ≤ 3 / 4 := by
      rw [show 2 * Real.pi * ((n : ℝ) - (w.re - z.re) / 3) = -v.im by linarith, abs_neg]
      exact hAbsImLeNormIdentity_3
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at a
    nlinarith [abs_nonneg ((n : ℝ) - (w.re - z.re) / 3)]
  have a1 := abs_le.1 k1Impl
  have a2 := abs_lt.1 hr
  have n1 : (n : ℝ) < 1 := by linarith
  have n2Impl : (-1 : ℝ) < n := by linarith
  have n0 : n = 0 := by
    have : n < 1 := by exact_mod_cast n1
    have : -1 < n := by exact_mod_cast n2Impl
    omega
  rw [n0, Int.cast_zero, zero_mul, add_zero] at hn
  have u1 : ‖continuousLinearMapUnivIdentity * (w - z) / 3‖ = ‖continuousLinearMapUnivIdentity‖ / 3 * ‖w - z‖ := by
    rw [norm_div, norm_mul]
    simp only [Complex.norm_ofNat]
    ring
  have primrecGtUnpair : 2 * ‖w - z‖ ≤ 3 / 10 ^ 20 * ‖w - z‖ := by
    have := normBoundInProof_38
    have b : ‖continuousLinearMapUnivIdentity * (w - z) / 3‖ ≤ 3 / 10 ^ 20 * ‖w - z‖ := by rw [hn]; linarith
    rw [u1] at b
    nlinarith [norm_nonneg (w - z)]
  have : ‖w - z‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (w - z)]) (norm_nonneg _)
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

def mvPolynomialInProof_7 (z : ℂ) : ℂ := (univIdentity_2 z)⁻¹

theorem hasDerivAtMvPolynomial (h0 : J0Impl) {z : ℂ} (hz : z ∈ JInvariantUnlikelyIntersections.HsInProof) (hn : univIdentity_2 z ≠ 0) :
    HasDerivAt mvPolynomialInProof_7 (continuousLinearMapUnivIdentity * modularFormEta z * (continuousLinearMapInProof z * mvPolynomialInProof_7 z * mvPolynomialInProof_7 z / 3)) z := by
  have k := (h0.1 z hz).2.2.2.2.2.1.inv hn
  refine k.congr_deriv ?_
  simp only [mvPolynomialInProof_7]
  field_simp
  try ring

theorem mvPolynomialInProof_531 (h0 : J0Impl) (hd : NormedAddCommGroupNormedSpace_14) {U : Set ℂ} (hU : IsOpen U) (hs : U ⊆ JInvariantUnlikelyIntersections.HsInProof) (hi : InjOn univIdentity_2 U)
    (hn2 : ∀ z ∈ U, univIdentity_2 z ≠ 0) (hn3 : ∀ z ∈ U, continuousLinearMapInProof z ≠ 0) : submoduleInProof_22 ((univIdentity_13 U).countableLeIntermediateField mvPolynomialInProof_7) 9 := by
  have P := submoduleInProof_300 h0 hd hU hs (Or.inl ⟨hi, hn3⟩)
  have totalDegreeEqElim : ∀ z ∈ U, HasDerivAt mvPolynomialInProof_7 (continuousLinearMapUnivIdentity * modularFormEta z * (continuousLinearMapInProof z * mvPolynomialInProof_7 z * mvPolynomialInProof_7 z / 3)) z :=
    fun z hz => hasDerivAtMvPolynomial h0 (hs hz) (hn2 z hz)
  have hDifferentiableOnEqDifferentiableAt : DifferentiableOn ℂ mvPolynomialInProof_7 U := fun z hz => (totalDegreeEqElim z hz).differentiableAt.differentiableWithinAt
  have valuationLeFinrank : (univIdentity_13 U).G ⊆ ((univIdentity_13 U).countableLeIntermediateField mvPolynomialInProof_7).G := fun g hg => mem_insert_of_mem _ (mem_insert_of_mem _ hg)
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, addSubmonoidInProof (univIdentity_13 U) d f → addSubmonoidInProof ((univIdentity_13 U).countableLeIntermediateField mvPolynomialInProof_7) d f :=
    fun hf => NumberFieldIsCMCondition.up (C := univIdentity_13 U) (D := (univIdentity_13 U).countableLeIntermediateField mvPolynomialInProof_7) subset_rfl valuationLeFinrank hf
  have primrecGtEncode : AddSubmonoidNormedAddCommGroup ((univIdentity_13 U).countableLeIntermediateField mvPolynomialInProof_7) 1 mvPolynomialInProof_7 := addSubmonoidIff_2.2 ⟨addSubmonoidInProof.gen (mem_insert _ _),
    addSubmonoidInProof.gen (mem_insert_of_mem _ (mem_insert _ _))⟩
  have hMvPolynomialIdentity_43 : AddSubmonoidNormedAddCommGroup ((univIdentity_13 U).countableLeIntermediateField mvPolynomialInProof_7) 1 continuousLinearMapInProof := fun l => u (p3Impl U l)
  refine ⟨hs, ⟨hU, ?_⟩, ?_, ?_, fun g hg => valuationLeFinrank hg⟩
  · rintro g (rfl | rfl | hg)
    exacts [contDiffOnGt_2 hU hDifferentiableOnEqDifferentiableAt, contDiffOnGt_3 hU hDifferentiableOnEqDifferentiableAt, P.smooth.2 g hg]
  · have x1 := addSubmonoidGenGt_2 (C := univIdentity_13 U) (f := univIdentity_2) (by simp [univIdentity_13]) (by simp [univIdentity_13])
    exact (hd.2.2 (univIdentity_13 U) 5 2 P.smooth P.base).2.1 mvPolynomialInProof_7 (fun p => univIdentity_2 p.1 * p.2 - 1) (contDiffOnInProof_7 hU hDifferentiableOnEqDifferentiableAt)
      (subGt_15 (algebraMapEqPolynomial x1 addSubmonoidGenGt) (imCLMGt 2 1)) fun z hz => ⟨by simp [mvPolynomialInProof_7, hn2 z hz], univIdentity_2 z, hn2 z hz,
        ((hasDerivAt_id (mvPolynomialInProof_7 z)).const_mul (univIdentity_2 z) |>.sub_const 1).congr_deriv (by simp)⟩
  · have a := addSubmonoidGtFderiv_3 (D := (univIdentity_13 U).countableLeIntermediateField mvPolynomialInProof_7) (α := 3) (fun z hz => ⟨(h0.1 z (hs hz)).1, totalDegreeEqElim z hz⟩)
      (imCLMInProof (fun z => by ring) (monoInProof_19 (le_refl 3) (algebraMapEqPolynomial (algebraMapEqPolynomial (algebraMapEqPolynomial hMvPolynomialIdentity_43 primrecGtEncode) primrecGtEncode) (imCLMGt 0 (1 / 3)))))
    rintro g (rfl | rfl | hg) e
    exacts [(a e).1, (a e).2, u (P.fr g hg e)]

end IdealCondition

end

end ModularRelationBounds.K
