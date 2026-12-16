module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimeConditionCondition

@[expose] public section

namespace Corollaries

private theorem oneDivLeOneDivOfLeLe_2 {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (1 : ℚ) / n ≤ 1 / m :=
  one_div_le_one_div_of_le (by exact_mod_cast hm) (by exact_mod_cast hmn)

private theorem addBound_452 {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : (1 : ℚ) / p + 1 / q < 1) : (1 : ℚ) / p + 1 / q ≤ 5 / 6 := by
  have hp0 : (0 : ℚ) < 1 / p := by positivity
  have hq0Impl : (0 : ℚ) < 1 / q := by positivity
  obtain hp1 | hp2 := lt_or_ge p 2
  · obtain rfl : p = 1 := by omega
    simp only [Nat.cast_one, div_one] at h
    linarith
  obtain hq1Impl | hq2Impl := lt_or_ge q 2
  · obtain rfl : q = 1 := by omega
    simp only [Nat.cast_one, div_one] at h
    linarith
  have hp' : (1 : ℚ) / p ≤ 1 / 2 := by
    simpa using oneDivLeOneDivOfLeLe_2 (m := 2) (by norm_num) hp2
  have hq' : (1 : ℚ) / q ≤ 1 / 2 := by
    simpa using oneDivLeOneDivOfLeLe_2 (m := 2) (by norm_num) hq2Impl
  obtain hp3 | hp3 := le_or_gt 3 p
  · have : (1 : ℚ) / p ≤ 1 / 3 := by
      simpa using oneDivLeOneDivOfLeLe_2 (m := 3) (by norm_num) hp3
    linarith
  obtain hq3 | hq3 := le_or_gt 3 q
  · have : (1 : ℚ) / q ≤ 1 / 3 := by
      simpa using oneDivLeOneDivOfLeLe_2 (m := 3) (by norm_num) hq3
    linarith
  obtain rfl : p = 2 := by omega
  obtain rfl : q = 2 := by omega
  norm_num at h

theorem leOrGt : CorollariesCondition_74 := by
  intro p q r hp hq hr h
  have hp0 : (0 : ℚ) < 1 / p := by positivity
  have hq0Impl : (0 : ℚ) < 1 / q := by positivity
  have hr0 : (0 : ℚ) < 1 / r := by positivity
  have idealLeOne {n : ℕ} (hn : 7 ≤ n) : (1 : ℚ) / n ≤ 1 / 7 := by
    simpa using oneDivLeOneDivOfLeLe_2 (m := 7) (by norm_num) hn
  obtain hLeOrGtIdentity_2 | hLeOrGtIdentity_2 := le_or_gt 7 r
  · linarith [addBound_452 hp hq (by linarith), idealLeOne hLeOrGtIdentity_2]
  obtain hLeOrGtIdentity | hLeOrGtIdentity := le_or_gt 7 q
  · linarith [addBound_452 hp hr (by linarith), idealLeOne hLeOrGtIdentity]
  obtain hValueNonneg_41 | hValueNonneg_41 := le_or_gt 7 p
  · linarith [addBound_452 hq hr (by linarith), idealLeOne hValueNonneg_41]
  interval_cases p <;> interval_cases q <;> interval_cases r <;> revert h <;> norm_num

end Corollaries
