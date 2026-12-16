module
public import P.DiophantineApplications.PowerFreeValueDensities.PowerFreeShortIntervalBound

@[expose] public section

namespace Corollaries.PowerFreeValues

open Finset Real

private theorem oneBound_351 (K : ℕ → ℕ → ℕ → ℕ) (a b : ℕ) :
    1 ≤ squarefreeShortIntervalThreshold K a b := by
  unfold squarefreeShortIntervalThreshold powerFreeShortIntervalThreshold corollariesUpdateCondition_7
  exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

private theorem powStrictBound_105 : (1 : ℝ) / 2 < 6 / π ^ 2 := by
  have hpi := Real.pi_lt_d2
  have hpos := Real.pi_pos
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

theorem hcountHlocNoeth : CorollariesUpdateConditionCondition_27 := by
  intro hcountImpl K hK a N L hN hNlt hlocNoeth
  have hbound := hcountImpl K hK a 1 N L hN hNlt hlocNoeth
  have hN1 : 1 ≤ N := le_trans (oneBound_351 K a 1) hN
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · subst h0
      rw [zero_pow (Nat.succ_ne_zero a)] at hNlt
      omega
    · exact h0
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  by_contra hNeInProof
  push Not at hNeInProof
  have hempty : {m ∈ Ioc N (N + L) | Squarefree m} = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun m hm hsq => hNeInProof m hm hsq
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
    abs_of_pos (by positivity)] at hbound
  have hlt : (1 : ℝ) / 2 * L < 6 / π ^ 2 * L :=
    mul_lt_mul_of_pos_right powStrictBound_105 hLr
  have hb : (L : ℝ) / ((1 : ℕ) + 1) = 1 / 2 * L := by norm_num; ring
  rw [hb] at hbound
  linarith

end Corollaries.PowerFreeValues
