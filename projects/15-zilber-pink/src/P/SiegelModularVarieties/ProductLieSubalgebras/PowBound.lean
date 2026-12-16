import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
set_option autoImplicit false
namespace SiegelOptimalBounds
variable {j R g : ℕ}
theorem AbsOfNonnegLeRflCondition.mvPolynomialOfNat {x : ℝ} (h : |x| ≤ 65536) : AbsOfNonnegLeRflCondition j R x := AbsOfNonnegLeRflCondition.ackBound h
theorem Le.cardInProof_31 (h : Le j R g) : Le (j + 2) R (Fintype.card (SiegelModularVarieties.idealMvPowerSeries_2 g × SiegelModularVarieties.idealMvPowerSeries_2 g)) := by
  simpa using (h.add h).mul (h.add h)
theorem Le.cardInProof_26 (h : Le j R g) : Le (j + 3) R (Fintype.card ((SiegelModularVarieties.idealMvPowerSeries_2 g × SiegelModularVarieties.idealMvPowerSeries_2 g) × (SiegelModularVarieties.idealMvPowerSeries_2 g × SiegelModularVarieties.idealMvPowerSeries_2 g))) := by
  rw [Fintype.card_prod]; exact h.cardInProof_31.mul h.cardInProof_31
theorem powBoundInProof_26 (C : ℝ) (k : ℕ) : ∃ c : ℕ, c = ⌈C⌉₊ + k ∧ ∀ B : ℝ, 2 ≤ B → C * B ^ k ≤ B ^ c := by
  refine ⟨_, rfl, fun B hB => ?_⟩
  have h : C ≤ 2 ^ ⌈C⌉₊ := (Nat.le_ceil C).trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (h.trans (pow_le_pow_left₀ (by norm_num) hB _)) (by positivity)
end SiegelOptimalBounds
