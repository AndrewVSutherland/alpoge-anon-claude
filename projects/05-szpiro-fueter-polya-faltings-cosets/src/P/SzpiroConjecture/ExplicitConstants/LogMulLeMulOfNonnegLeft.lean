module
public import P.SzpiroConjecture.ExplicitConstants.LogCondition

@[expose] public section

namespace Corollaries

private lemma maxLeTrans_5 (A B : ℤ) :
    |(negCubicDiscr A B : ℝ)| ≤ (max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2) ^ 6 := by
  set M := max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2
  have h1 : (|A| : ℝ) ^ 3 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : (B : ℝ) ^ 2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have h3 : (2 : ℝ) ≤ M := le_max_right _ _
  have hD : |(negCubicDiscr A B : ℝ)| ≤ 4 * (|A| : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2 := by
    unfold negCubicDiscr
    push_cast
    calc |4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2| ≤ |4 * (A : ℝ) ^ 3| + |27 * (B : ℝ) ^ 2| :=
          abs_add_le _ _
      _ = 4 * |(A : ℝ)| ^ 3 + 27 * (B : ℝ) ^ 2 := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (B : ℝ))]
          norm_num
  have h32 : (32 : ℝ) ≤ M ^ 5 := by
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ M ^ 5 := pow_le_pow_left₀ (by norm_num) h3 5
  calc |(negCubicDiscr A B : ℝ)| ≤ 4 * (|A| : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2 := hD
    _ ≤ 32 * M := by linarith
    _ ≤ M ^ 5 * M := by nlinarith
    _ = M ^ 6 := by ring

private lemma logLeMul_39 (A B : ℤ) (hD : negCubicDiscr A B ≠ 0) :
    Real.log |(negCubicDiscr A B : ℝ)| ≤ 6 * logCurveHeight A B := by
  have hpos : 0 < |(negCubicDiscr A B : ℝ)| := abs_pos.mpr (by exact_mod_cast hD)
  calc Real.log |(negCubicDiscr A B : ℝ)|
      ≤ Real.log ((max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2) ^ 6) :=
        Real.log_le_log hpos (maxLeTrans_5 A B)
    _ = 6 * logCurveHeight A B := by
        rw [Real.log_pow, logCurveHeight]
        norm_num

theorem logMulLeMulOfNonnegLeft : CorollariesCondition_234 := by
  rintro c ⟨hc, h⟩
  refine ⟨by positivity, fun A B hD hR P hP => ?_⟩
  calc c / 6 * Real.log |(negCubicDiscr A B : ℝ)| ≤ c / 6 * (6 * logCurveHeight A B) :=
        mul_le_mul_of_nonneg_left (logLeMul_39 A B hD) (by positivity)
    _ = c * logCurveHeight A B := by ring
    _ ≤ filterLimUnder P := h A B hD hR P hP

end Corollaries

end
