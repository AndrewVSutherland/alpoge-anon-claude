module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.MinConditionCondition

@[expose] public section

namespace Arithmetic.Roth

theorem minCondition_2 : MinCondition_2 := by
  intro n r v hn hr hnr hvImpl
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hValuationLeOne : (0 : ℝ) ≤ n * v / r := by positivity
  by_cases h : v ≤ r ^ 2
  · have hk : subInProof_40 r v = 1 := by rw [subInProof_40, if_pos h]
    have he : toFunPowerSeries r v = v := by rw [toFunPowerSeries, hk, Nat.div_one]
    refine ⟨by rw [he]; exact h, by  rw [hk, he, one_mul], ?_⟩
    rw [hk, he, one_mul, ← tsub_tsub_eq_min v (n - 1), Nat.cast_sub (Nat.sub_le v (n - 1))]
    linarith
  · push_neg at h
    obtain ⟨k, hLogHeight_12⟩ : ∃ k, k = v / r := ⟨_, rfl⟩
    have hk : subInProof_40 r v = k := by rw [subInProof_40, if_neg (not_le.mpr h), hLogHeight_12]
    have hdm : r * k + v % r = v := by rw [hLogHeight_12]; exact Nat.div_add_mod v r
    have hmodImpl : v % r < r := Nat.mod_lt v (by omega)
    have hrrImpl : r * r ≤ v := by nlinarith
    have hrk : r ≤ k := by
      rw [hLogHeight_12]; exact (Nat.le_div_iff_mul_le (by omega)).2 hrrImpl
    have hlo : r * k ≤ v := by omega
    have hhi : v < (r + 1) * k := by nlinarith
    have he : toFunPowerSeries r v = r := by
      rw [toFunPowerSeries, hk]
      have hk0Impl : 0 < k := by omega
      apply le_antisymm
      · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hk0Impl).2 hhi)
      · exact (Nat.le_div_iff_mul_le hk0Impl).2 hlo
    have hrv : r ≤ v := by nlinarith
    have hminImpl : min v (n - 1) = n - 1 := min_eq_right (by omega)
    refine ⟨by rw [he]; nlinarith, by rw [hk, he, mul_comm]; exact hlo, ?_⟩
    rw [hk, he, hminImpl, Nat.cast_mul, Nat.cast_sub (show n - 1 ≤ r by omega), Nat.cast_sub hn, Nat.cast_one]
    have hv' : (v : ℝ) = r * k + (v % r : ℕ) := by exact_mod_cast hdm.symm
    have hs : ((v % r : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast hmodImpl
    have hPowIdentity_282 : (r : ℝ) ≤ k := by exact_mod_cast hrk
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hScIdentity_5 : (r : ℝ) * k ≤ v := by exact_mod_cast hlo
    have hnk : (n : ℝ) * k ≤ n * v / r := by
      rw [le_div_iff₀ hr0]
      nlinarith [mul_le_mul_of_nonneg_left hScIdentity_5 (by linarith : (0 : ℝ) ≤ n)]
    nlinarith

end Arithmetic.Roth
