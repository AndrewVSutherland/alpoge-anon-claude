module
public import P.SzpiroConjecture.MinimalDiscriminants.TwoCubic

public section

namespace Corollaries

open AbcStatement Real

private lemma castRingHomEqMax (W : WeierstrassCurve ℤ) :
    maxInProof_4 (W.map (Int.castRingHom ℂ)) = max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := by
  simp [maxInProof_4, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Complex.norm_intCast,
    sq_abs]

private lemma mulLeMax_17 (W : WeierstrassCurve ℤ) :
    1728 * |(W.Δ : ℝ)| ≤ 2 * max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := by
  have hrel : (1728 : ℝ) * W.Δ = (W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2 := by
    exact_mod_cast W.c_relation
  have h1 : 1728 * |(W.Δ : ℝ)| ≤ |(W.c₄ : ℝ)| ^ 3 + (W.c₆ : ℝ) ^ 2 := by
    calc 1728 * |(W.Δ : ℝ)| = |(W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2| := by
          rw [← hrel, abs_mul]; norm_num
      _ ≤ |(W.c₄ : ℝ) ^ 3| + |(W.c₆ : ℝ) ^ 2| := abs_sub _ _
      _ = |(W.c₄ : ℝ)| ^ 3 + (W.c₆ : ℝ) ^ 2 := by rw [abs_pow, abs_pow, sq_abs]
  have h2 := le_max_left (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2)
  have h3 := le_max_right (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2)
  linarith

private lemma faltingsHeightIntLeLog (hA : WeierstrassCurveMaxCondition_2) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hs : 0 < maxInProof_4 (W.map (Int.castRingHom ℂ))) :
    faltingsHeightInt W ≤ (1 / 12) * log (maxInProof_4 (W.map (Int.castRingHom ℂ))) := by
  set V := W.map (Int.castRingHom ℂ)
  have hWeierstrassCurveDistinct : V.Δ ≠ 0 := by simpa [V, WeierstrassCurve.map_Δ] using hΔ
  have hlowImpl := hA V hWeierstrassCurveDistinct
  have hpos : 0 < maxInProof_4 V ^ (-(1 / 6 : ℝ)) := rpow_pos_of_pos hs _
  have differentiableOnEqExp := log_le_log hpos hlowImpl
  rw [log_rpow hs] at differentiableOnEqExp
  unfold faltingsHeightInt
  linarith

theorem castRingHomHsize : NaturalInequalityAtCondition_17 := by
  intro hA hG ε K hε hε' hK hN W hΔ hminImpl
  have hS := hG ε K hε hε' hK hN W hΔ hminImpl
  set s := maxInProof_4 (W.map (Int.castRingHom ℂ))
  have hsize : s = max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := castRingHomEqMax W
  have hValuePos_39 : 0 < |(W.Δ : ℝ)| := abs_pos.mpr (by exact_mod_cast hΔ)
  have hs : 0 < s := by
    have := mulLeMax_17 W
    rw [← hsize] at this
    linarith
  have hM :
      s ≤ 6 ^ 12 * (K * (36 * (corollariesInProof_3 W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := by
    refine le_trans ?_ hS
    rw [hsize]
    push_cast
    exact le_max_left _ _
  have h5 : 0 < 1 - 5 * ε := by linarith
  have inlInr : 0 < (corollariesInProof_3 W : ℝ) := by
    rcases (Nat.cast_nonneg (corollariesInProof_3 W) : (0 : ℝ) ≤ _).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, mul_zero, zero_rpow (by linarith), mul_zero,
        zero_rpow (div_pos (by norm_num) h5).ne', mul_zero] at hM
      linarith
  have pointsInProof_13 : 0 < 36 * (corollariesInProof_3 W : ℝ) := by positivity
  have hK0 : 0 < K := by linarith
  have hX : 0 < K * (36 * (corollariesInProof_3 W : ℝ)) ^ (1 + ε) := mul_pos hK0 (rpow_pos_of_pos pointsInProof_13 _)
  have differentiableOnEqExp := log_le_log hs hM
  rw [log_mul (by positivity) (rpow_pos_of_pos hX _).ne', log_rpow hX, log_mul hK0.ne'
    (rpow_pos_of_pos pointsInProof_13 _).ne', log_rpow pointsInProof_13, log_pow] at differentiableOnEqExp
  have hh := faltingsHeightIntLeLog hA W hΔ hs
  have key : (1 / 12 : ℝ) * (↑(12 : ℕ) * log 6 + 6 / (1 - 5 * ε) *
      (log K + (1 + ε) * log (36 * (corollariesInProof_3 W : ℝ)))) =
      log 6 + (log K + (1 + ε) * log (36 * (corollariesInProof_3 W : ℝ))) / (2 * (1 - 5 * ε)) := by
    field_simp
    push_cast
    ring
  linarith [key]

end Corollaries
