module
public import P.SzpiroConjecture.MinimalDiscriminants.TwoCubic

public section

namespace Corollaries

open MeasureTheory Metric Polynomial

private lemma twoCubicEqPow (W : WeierstrassCurve ℂ) (u : ℂ) :
    twoCubic W (u - W.b₂ / 12) = 4 * u ^ 3 - W.c₄ / 12 * u - W.c₆ / 216 := by
  simp only [twoCubic, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

private lemma twoCubicNeZero_2 (W : WeierstrassCurve ℂ) : ∀ᵐ x : ℂ, twoCubic W x ≠ 0 := by
  set p : ℂ[X] := C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆ with optionEquivLeftInProof_9
  have hp : p ≠ 0 := by
    intro h
    have h3 := congrArg (fun q : ℂ[X] ↦ q.coeff 3) h
    simp [optionEquivLeftInProof_9] at h3
  have hzeroImpl : {x : ℂ | twoCubic W x = 0} = {x | IsRoot p x} := by
    ext x
    simp [optionEquivLeftInProof_9, twoCubic]
  have mvPolynomialInProof_1019 : volume {x : ℂ | twoCubic W x = 0} = 0 := by
    rw [hzeroImpl]
    exact (finite_setOfPred_isRoot hp).measure_zero _
  rw [ae_iff]
  simpa using mvPolynomialInProof_1019

private lemma twoCubicLePow (W : WeierstrassCurve ℂ) {R : ℝ} (hR : 0 < R)
    (hc₄ : ‖W.c₄‖ ≤ R ^ 2) (hValueNeZero_19 : ‖W.c₆‖ ≤ R ^ 3) {x : ℂ} (hx : x ∈ ball (-(W.b₂ / 12)) R) :
    ‖twoCubic W x‖ ≤ 5 * R ^ 3 := by
  set u := x + W.b₂ / 12 with starProjectionInProof
  have hu : ‖u‖ ≤ R := by
    rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at hx
    exact hx.le
  have hxu : x = u - W.b₂ / 12 := by rw [starProjectionInProof]; ring
  rw [hxu, twoCubicEqPow]
  have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
  have hu3 : ‖u‖ ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ hu0 hu 3
  have hNormEqMulLeMul : ‖W.c₄‖ * ‖u‖ ≤ R ^ 2 * R := mul_le_mul hc₄ hu hu0 (by positivity)
  calc ‖4 * u ^ 3 - W.c₄ / 12 * u - W.c₆ / 216‖
      ≤ ‖4 * u ^ 3‖ + ‖W.c₄ / 12 * u‖ + ‖W.c₆ / 216‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ = 4 * ‖u‖ ^ 3 + ‖W.c₄‖ * ‖u‖ / 12 + ‖W.c₆‖ / 216 := by
        simp only [norm_mul, norm_pow, norm_div, Complex.norm_ofNat]
        ring
    _ ≤ 5 * R ^ 3 := by nlinarith [pow_pos hR 3]

theorem notLtLeAntisymm : CorollariesCondition_252 := by
  intro hint W hΔ
  have hS : 0 < maxInProof_4 W := by
    by_contra hlt
    have hle := not_lt.1 hlt
    have h₄ : ‖W.c₄‖ ^ 3 = 0 :=
      le_antisymm ((le_max_left _ _).trans hle) (by positivity)
    have h₆ : ‖W.c₆‖ ^ 2 = 0 :=
      le_antisymm ((le_max_right _ _).trans hle) (by positivity)
    have hc₄ : W.c₄ = 0 := norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h₄)
    have hValueNeZero_19 : W.c₆ = 0 := norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h₆)
    apply hΔ
    have h := W.c_relation
    rw [hc₄, hValueNeZero_19] at h
    linear_combination h / 1728
  set R := maxInProof_4 W ^ (1 / 6 : ℝ) with maxInProof_118
  have hR : 0 < R := Real.rpow_pos_of_pos hS _
  have hMonoIdentity_34 : R ^ 6 = maxInProof_4 W := by
    rw [maxInProof_118, ← Real.rpow_natCast, ← Real.rpow_mul hS.le]
    norm_num
  have hc₄ : ‖W.c₄‖ ≤ R ^ 2 := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
    rw [← pow_mul, hMonoIdentity_34]
    exact le_max_left _ _
  have hValueNeZero_19 : ‖W.c₆‖ ≤ R ^ 3 := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
    rw [← pow_mul, hMonoIdentity_34]
    exact le_max_right _ _
  have hinv : maxInProof_4 W ^ (-(1 / 6 : ℝ)) = R⁻¹ := Real.rpow_neg hS.le _
  have hf : Integrable fun x : ℂ ↦ ‖twoCubic W x‖⁻¹ := hint W hΔ
  have hdisc : ∫ _ in ball (-(W.b₂ / 12)) R, (5 * R ^ 3)⁻¹ ≤
      ∫ x in ball (-(W.b₂ / 12)) R, ‖twoCubic W x‖⁻¹ := by
    refine setIntegral_mono_on_ae (integrableOn_const measure_ball_lt_top.ne) hf.integrableOn
      measurableSet_ball ?_
    filter_upwards [twoCubicNeZero_2 W] with x hx hxb
    exact inv_anti₀ (norm_pos_iff.2 hx) (twoCubicLePow W hR hc₄ hValueNeZero_19 hxb)
  have hBallIdentity_14 : ∫ x in ball (-(W.b₂ / 12)) R, ‖twoCubic W x‖⁻¹ ≤ ∫ x, ‖twoCubic W x‖⁻¹ :=
    setIntegral_le_integral hf (ae_of_all _ fun x ↦ inv_nonneg.2 (norm_nonneg _))
  rw [setIntegral_const, measureReal_def, Complex.volume_ball, smul_eq_mul] at hdisc
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
    ENNReal.coe_toReal, NNReal.coe_real_pi] at hdisc
  have hvalImpl : R ^ 2 * Real.pi * (5 * R ^ 3)⁻¹ = Real.pi / 5 * R⁻¹ := by
    field_simp
  rw [hvalImpl] at hdisc
  rw [hinv, curveArea]
  have numberFieldHouse_3 : 0 < R⁻¹ := inv_pos.2 hR
  nlinarith [Real.pi_gt_three]

end Corollaries
