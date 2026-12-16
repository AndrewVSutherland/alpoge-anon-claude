module

public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.CorollariesCondition2

@[expose] public section

noncomputable section

namespace Corollaries

open Polynomial Finset

open scoped Classical in
private lemma toFinsetBound_3 {f : ℤ[X]} {k : ℕ}
    (hfin : {m : ℤ | IsPowerFree k (f.eval m)}.Finite) (N H : ℕ) :
    powerFreeCountIoc f k N H ≤ hfin.toFinset.card := by
  unfold powerFreeCountIoc
  apply Finset.card_le_card
  intro m hm
  rw [Finset.mem_filter] at hm
  simpa using hm.2

theorem evalNotInfinite : CorollariesCondition_240 := by
  intro hEqInProof_42 hpos f hf k hk hloc
  have hc : 0 < powerFreeDensity f k := (hpos f hf k hk).2 hloc
  by_contra hinf
  have hfin : {m : ℤ | IsPowerFree k (f.eval m)}.Finite := Set.not_infinite.mp hinf
  obtain ⟨N₀, hN₀⟩ := hEqInProof_42 f hf k hk 1 one_pos (powerFreeDensity f k / 2) (half_pos hc)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (hfin.toFinset.card : ℝ) / powerFreeDensity f k)
  set N := max N₀ M with hN
  have hbound := hN₀ N N (le_max_left _ _) (by rw [Real.rpow_one]) le_rfl
  have hcountImpl : (powerFreeCountIoc f k N N : ℝ) ≤ hfin.toFinset.card := by
    exact_mod_cast toFinsetBound_3 hfin N N
  have hMN : (M : ℝ) ≤ N := by exact_mod_cast le_max_right N₀ M
  have hlowImpl := (abs_le.mp hbound).1
  rw [div_lt_iff₀ hc] at hM
  nlinarith

end Corollaries
