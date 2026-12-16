module
public import P.SzpiroConjecture.ExplicitConstants.LogCondition

namespace Corollaries

private lemma logMaxNonneg_3 (A B : ℤ) : 0 ≤ logCurveHeight A B :=
  Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))

private lemma mulBoundInProof_290 {J j₀ g d : ℝ} (hJImpl : 0 ≤ J) (hJ₀ : J < j₀) (hg : 0 < g)
    (hd : g * (j₀ + 1) ≤ d) : 1 / d * J ≤ 1 / g := by
  have hd₀ : 0 < d := lt_of_lt_of_le (mul_pos hg (by linarith)) hd
  rw [one_div_mul_eq_div, div_le_div_iff₀ hd₀ hg, one_mul]
  calc J * g ≤ (j₀ + 1) * g := mul_le_mul_of_nonneg_right (by linarith) hg.le
    _ = g * (j₀ + 1) := mul_comm _ _
    _ ≤ d := hd

private lemma valuePos_199 (H : ℕ) : 0 < corollariesInProof_136 H := by
  unfold corollariesInProof_136
  positivity

public theorem rangeFactorialOneDivPos : RangeFactorialCondition_2 := by
  intro K cardCondition_62 argumentInProof_4
  obtain ⟨hc, expInProof_151⟩ := cardCondition_62
  have hL : (0 : ℝ) < (rangeFactorial_9 : ℝ) := one_div_pos.mp hc
  have hderivLift : rangeFactorial_9 ≤ maxRangeFactorial K := le_max_left _ _
  have numInProof_5 : corollariesInProof_136 (corollariesInProof_61 K) * (corollariesInProof_61 K + 1) ≤ maxRangeFactorial K :=
    le_max_right rangeFactorial_9 (corollariesInProof_121 K)
  have hRangeFactorialEqHderivLift : (rangeFactorial_9 : ℝ) ≤ (maxRangeFactorial K : ℝ) := by exact_mod_cast hderivLift
  have hCorollariesBound : (corollariesInProof_136 (corollariesInProof_61 K) : ℝ) * ((corollariesInProof_61 K : ℝ) + 1) ≤
      (maxRangeFactorial K : ℝ) := by exact_mod_cast numInProof_5
  have hD : (0 : ℝ) < (maxRangeFactorial K : ℝ) := hL.trans_le hRangeFactorialEqHderivLift
  have hg : (0 : ℝ) < (corollariesInProof_136 (corollariesInProof_61 K) : ℝ) := by
    exact_mod_cast valuePos_199 (corollariesInProof_61 K)
  unfold jumpVojtaConst
  refine ⟨one_div_pos.mpr hD, fun A B hΔ hred P hP ↦ ?_⟩
  have hJImpl := logMaxNonneg_3 A B
  by_cases hbig : (corollariesInProof_61 K : ℝ) ≤ logCurveHeight A B
  · calc 1 / (maxRangeFactorial K : ℝ) * logCurveHeight A B ≤ 1 / (rangeFactorial_9 : ℝ) * logCurveHeight A B :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hL hRangeFactorialEqHderivLift) hJImpl
      _ ≤ filterLimUnder P := expInProof_151 A B hΔ hred hbig P hP
  · rw [not_le] at hbig
    exact (mulBoundInProof_290 hJImpl hbig hg hCorollariesBound).trans
      (argumentInProof_4 A B hΔ (corollariesInProof_61 K) hbig.le P hP)

end Corollaries
