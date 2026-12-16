module
public import P.SzpiroConjecture.MinimalDiscriminants.TwoCubic

@[expose] public section

namespace Corollaries

open AbcStatement NumberField Real Module

private lemma maxBound_66 (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) :
    maxInProof_4 W ≤ 1729 * ‖W.Δ‖ * max 1 ‖W.c₄ ^ 3 / W.Δ‖ := by
  have hPowBound_105 : 0 < ‖W.Δ‖ := norm_pos_iff.mpr hΔ
  have hj : ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖ = ‖W.c₄‖ ^ 3 := by
    rw [norm_div, norm_pow, div_mul_cancel₀ _ hPowBound_105.ne']
  have h1 : (1 : ℝ) ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ := le_max_left _ _
  have h2 : ‖W.c₄ ^ 3 / W.Δ‖ ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ := le_max_right _ _
  have h6Impl : ‖W.c₆‖ ^ 2 ≤ ‖W.c₄‖ ^ 3 + 1728 * ‖W.Δ‖ := by
    have hc : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
    calc ‖W.c₆‖ ^ 2 = ‖W.c₄ ^ 3 - 1728 * W.Δ‖ := by rw [← norm_pow, hc]
      _ ≤ ‖W.c₄ ^ 3‖ + ‖(1728 : ℂ) * W.Δ‖ := norm_sub_le _ _
      _ = ‖W.c₄‖ ^ 3 + 1728 * ‖W.Δ‖ := by
        rw [norm_pow, norm_mul]
        norm_num
  unfold maxInProof_4
  apply max_le
  · nlinarith
  · nlinarith

private lemma maxPos (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) : 0 < maxInProof_4 W := by
  by_contra! h
  have h4 : W.c₄ = 0 := norm_eq_zero.mp <| (pow_eq_zero_iff three_ne_zero).mp <|
    le_antisymm ((le_max_left _ _).trans h) (by positivity)
  have h6Impl : W.c₆ = 0 := norm_eq_zero.mp <| (pow_eq_zero_iff two_ne_zero).mp <|
    le_antisymm ((le_max_right _ _).trans h) (by positivity)
  have hc := W.c_relation
  rw [h4, h6Impl] at hc
  exact hΔ (by simpa using hc)

private lemma logBound_650 (hA : WeierstrassCurveMaxCondition_2) (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) :
    -log (‖W.Δ‖ * curveArea W ^ 6) ≤ log (max 1 ‖W.c₄ ^ 3 / W.Δ‖) + log 1729 := by
  have hS := maxPos W hΔ
  have hPowBound_105 : 0 < ‖W.Δ‖ := norm_pos_iff.mpr hΔ
  have hlowImpl := hA W hΔ
  have hr : 0 < maxInProof_4 W ^ (-(1 / 6 : ℝ)) := rpow_pos_of_pos hS _
  have h6Impl : (maxInProof_4 W ^ (-(1 / 6 : ℝ))) ^ 6 = (maxInProof_4 W)⁻¹ := by
    rw [← rpow_mul_natCast hS.le, ← rpow_neg_one]
    norm_num
  have hpowImpl : (maxInProof_4 W)⁻¹ ≤ curveArea W ^ 6 := by
    rw [← h6Impl]
    exact pow_le_pow_left₀ hr.le hlowImpl 6
  have hq : 0 < ‖W.Δ‖ * (maxInProof_4 W)⁻¹ := mul_pos hPowBound_105 (inv_pos.mpr hS)
  have hm : (0 : ℝ) < max 1 ‖W.c₄ ^ 3 / W.Δ‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hle : -log (‖W.Δ‖ * curveArea W ^ 6) ≤ -log (‖W.Δ‖ * (maxInProof_4 W)⁻¹) := by
    apply neg_le_neg
    exact log_le_log hq (mul_le_mul_of_nonneg_left hpowImpl hPowBound_105.le)
  have hsize : maxInProof_4 W * (‖W.Δ‖)⁻¹ ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ * 1729 := by
    rw [mul_inv_le_iff₀ hPowBound_105]
    linarith [maxBound_66 W hΔ]
  calc -log (‖W.Δ‖ * curveArea W ^ 6) ≤ -log (‖W.Δ‖ * (maxInProof_4 W)⁻¹) := hle
    _ = log (maxInProof_4 W * (‖W.Δ‖)⁻¹) := by
      rw [← log_inv, mul_inv, inv_inv, mul_comm]
    _ ≤ log (max 1 ‖W.c₄ ^ 3 / W.Δ‖ * 1729) :=
      log_le_log (mul_pos hS (inv_pos.mpr hPowBound_105)) hsize
    _ = log (max 1 ‖W.c₄ ^ 3 / W.Δ‖) + log 1729 := log_mul hm.ne' (by norm_num)

theorem finrankFinrankPos_20 : CorollariesCondition_215 := by
  intro hA F _ _ W hΔ
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hcard : (Fintype.card (F →+* ℂ) : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.Embeddings.card F ℂ
  have hloc : ∀ σ : F →+* ℂ, -log (‖σ W.Δ‖ * curveArea (W.map σ) ^ 6) ≤
      log (max 1 ‖σ (jInv W)‖) + log 1729 := by
    intro σ
    have hMulDivAssoc : (W.map σ).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero σ).mpr hΔ
    have key := logBound_650 hA (W.map σ) hMulDivAssoc
    have hj : σ (jInv W) = (W.map σ).c₄ ^ 3 / (W.map σ).Δ := by
      simp [jInv, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]
    rw [hj, ← WeierstrassCurve.map_Δ]
    exact key
  have hsum : -(∑ σ : F →+* ℂ, log (‖σ W.Δ‖ * curveArea (W.map σ) ^ 6)) ≤
      (∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv W)‖)) + finrank ℚ F * log 1729 := by
    rw [← Finset.sum_neg_distrib, ← hcard, ← nsmul_eq_mul, ← Finset.card_univ,
      ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => hloc σ
  unfold logMinDiscLog naiveCurveHeight
  have hdivImpl : -(∑ σ : F →+* ℂ, log (‖σ W.Δ‖ * curveArea (W.map σ) ^ 6)) / finrank ℚ F ≤
      (∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv W)‖)) / finrank ℚ F + log 1729 := by
    rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
    linarith
  rw [neg_div] at hdivImpl
  linarith

end Corollaries

