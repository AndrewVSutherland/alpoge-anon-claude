module
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.ExpLog
public import Mathlib.Analysis.SpecialFunctions.Artanh

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

open scoped ComplexConjugate

private theorem addIdentity_775 (z : ℍ) (w : ℂ) :
    upperHalfPlane_3 z w = (z.re : ℂ) + (z.im : ℂ) * (Complex.I * (1 + w) / (1 - w)) :=
  rfl

private theorem addIdentity_1041 (z : ℍ) : (z : ℂ) = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

private theorem conjEqMul_3 (z : ℍ) : conj (z : ℂ) = (z.re : ℂ) - (z.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

private theorem subNeZero_12 {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  simp [← h] at hw

private theorem subEqMul_16 (z : ℍ) {w : ℂ} (hw : 1 - w ≠ 0) :
    upperHalfPlane_3 z w - z = (z.im : ℂ) * Complex.I * (2 * w) / (1 - w) := by
  rw [addIdentity_775, addIdentity_1041]
  field_simp
  ring

private theorem conjEqMul (z : ℍ) {w : ℂ} (hw : 1 - w ≠ 0) :
    upperHalfPlane_3 z w - conj (z : ℂ) = (z.im : ℂ) * Complex.I * 2 / (1 - w) := by
  rw [addIdentity_775, conjEqMul_3]
  field_simp
  ring

theorem zIdentity_33 (z : ℍ) : upperHalfPlane_3 z 0 = z := by
  rw [addIdentity_775, addIdentity_1041]
  simp

theorem normIdentity_31 (z : ℍ) {w : ℂ} (hw : ‖w‖ < 1) :
    (upperHalfPlane_3 z w).im = z.im * (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  have h1 : Complex.normSq (1 - w) ≠ 0 :=
    (Complex.normSq_pos.mpr (subNeZero_12 hw)).ne'
  rw [addIdentity_775, mul_div_assoc, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.div_re, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.sub_im,
    Complex.one_im, Complex.normSq_apply] at h1 ⊢
  field_simp
  ring

theorem valuePos_76 (z : ℍ) {w : ℂ} (hw : ‖w‖ < 1) : 0 < (upperHalfPlane_3 z w).im := by
  rw [normIdentity_31 z hw]
  have h1 : 0 < ‖1 - w‖ := norm_pos_iff.mpr (subNeZero_12 hw)
  have h2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have := z.im_pos
  positivity

theorem analyticOnNhdMetric (z : ℍ) : AnalyticOnNhd ℂ (upperHalfPlane_3 z) (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro w hw
  have h1 : 1 - w ≠ 0 := subNeZero_12 (by simpa using hw)
  rw [show upperHalfPlane_3 z = fun w ↦ (z.re : ℂ) + (z.im : ℂ) * (Complex.I * (1 + w) / (1 - w)) from
    funext (addIdentity_775 z)]
  fun_prop (disch := exact h1)

theorem injOnMetric (z : ℍ) : Set.InjOn (upperHalfPlane_3 z) (Metric.ball 0 1) := by
  intro w₁ hw₁ w₂ hw₂ h
  have h₁ : 1 - w₁ ≠ 0 := subNeZero_12 (by simpa using hw₁)
  have h₂ : 1 - w₂ ≠ 0 := subNeZero_12 (by simpa using hw₂)
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  simp only [addIdentity_775, add_right_inj] at h
  field_simp at h
  linear_combination h / 2

theorem distEqArtanh (z : ℍ) {w : ℂ} (hw : ‖w‖ < 1) :
    dist z (ofComplex (upperHalfPlane_3 z w)) = 2 * Real.artanh ‖w‖ := by
  have h1 := subNeZero_12 hw
  have h1Impl : 0 < ‖1 - w‖ := norm_pos_iff.mpr h1
  have hy := z.im_pos
  have hζ : ((ofComplex (upperHalfPlane_3 z w) : ℍ) : ℂ) = upperHalfPlane_3 z w := by
    rw [ofComplex_apply_of_im_pos (valuePos_76 z hw)]
  have e1 : ‖(z : ℂ) - upperHalfPlane_3 z w‖ = 2 * z.im * ‖w‖ / ‖1 - w‖ := by
    rw [norm_sub_rev, subEqMul_16 z h1]
    simp [abs_of_pos hy]
    ring
  have e2 : ‖(z : ℂ) - conj (upperHalfPlane_3 z w)‖ = 2 * z.im / ‖1 - w‖ := by
    rw [← Complex.norm_conj, map_sub, Complex.conj_conj, norm_sub_rev, conjEqMul z h1]
    simp [abs_of_pos hy]
    ring
  have ht := tanh_half_dist z (ofComplex (upperHalfPlane_3 z w))
  rw [hζ, Complex.dist_eq, Complex.dist_eq, e1, e2] at ht
  have ht' : Real.tanh (dist z (ofComplex (upperHalfPlane_3 z w)) / 2) = ‖w‖ := by
    rw [ht]
    field_simp
  rw [← ht', Real.artanh_tanh]
  ring

theorem metricIdentity_2 (z : ℍ) (ρ : ℝ) :
    upperHalfPlane_3 z '' Metric.ball 0 (Real.tanh (ρ / 2)) = (↑) '' Metric.ball z ρ := by
  ext ζ
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_ball_zero_iff] at hw
    have hw1 : ‖w‖ < 1 := hw.trans (Real.tanh_lt_one _)
    refine ⟨ofComplex (upperHalfPlane_3 z w), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_comm, distEqArtanh z hw1]
      have := Real.artanh_lt_artanh (by linarith [norm_nonneg w]) (Real.tanh_lt_one _) hw
      rw [Real.artanh_tanh] at this
      linarith
    · rw [ofComplex_apply_of_im_pos (valuePos_76 z hw1)]
  · rintro ⟨ζ, hζ, rfl⟩
    rw [Metric.mem_ball] at hζ
    have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
    have hq : (ζ : ℂ) - conj (z : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith [ζ.im_pos, z.im_pos]
    have hn : ‖((ζ : ℂ) - z) / ((ζ : ℂ) - conj (z : ℂ))‖ = Real.tanh (dist z ζ / 2) := by
      rw [tanh_half_dist, Complex.dist_eq, Complex.dist_eq, norm_div, norm_sub_rev (ζ : ℂ),
        ← Complex.norm_conj ((z : ℂ) - conj (ζ : ℂ)), map_sub, Complex.conj_conj,
        norm_sub_rev (conj (z : ℂ))]
    refine ⟨((ζ : ℂ) - z) / ((ζ : ℂ) - conj (z : ℂ)), ?_, ?_⟩
    · rw [mem_ball_zero_iff, hn]
      have hd : dist z ζ / 2 < ρ / 2 := by rw [dist_comm]; linarith
      have := Real.neg_one_lt_tanh (dist z ζ / 2)
      have := Real.tanh_lt_one (dist z ζ / 2)
      rwa [← Real.artanh_lt_artanh_iff ⟨by assumption, by assumption⟩
        ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩, Real.artanh_tanh, Real.artanh_tanh]
    · rw [addIdentity_775]
      rw [conjEqMul_3] at hq ⊢
      rw [addIdentity_1041 z]
      generalize (ζ : ℂ) = a at hq ⊢
      generalize (z.re : ℂ) = x at hq ⊢
      generalize (z.im : ℂ) = y at hy hq ⊢
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      rw [one_add_div hq, one_sub_div hq]
      have hd : a - (x - y * Complex.I) - (a - (x + y * Complex.I)) = 2 * y * Complex.I := by ring
      rw [hd]
      field_simp
      ring

end UpperHalfPlane
