module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimeConditionCondition

@[expose] public section

namespace Corollaries

open AbcStatement

private lemma naturalRadicalPos (m : ℕ) : 0 < naturalRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma naturalRadicalDivisibility {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) : naturalRadical m ∣ naturalRadical n :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono h hn)

private lemma dvdDvd_10 {m P : ℕ} (hm : 0 < m) (hP : 0 < P)
    (h : ∀ l : ℕ, l.Prime → l ∣ m → ¬ l ^ 2 ∣ m → l ∣ P) : ArithmeticAbelianHeightsCondition_11 2 (m * P ^ 2) := by
  refine ⟨by positivity, fun l hl hlm => ?_⟩
  by_cases hValueNonneg_30 : l ∣ P
  · exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hValueNonneg_30 2) m
  · have hl' : l ∣ m := (hl.dvd_mul.1 hlm).resolve_right fun h' => hValueNonneg_30 (hl.dvd_of_dvd_pow h')
    by_cases hsq : l ^ 2 ∣ m
    · exact Dvd.dvd.mul_right hsq _
    · exact absurd (h l hl hl' hsq) hValueNonneg_30

theorem hfullToFinset : CorollariesCondition_204 := by
  intro hfull hradImpl hfin
  set P := ∏ p ∈ hfin.toFinset, p
  have hP : 0 < P := Finset.prod_pos fun p hp => (hfin.mem_toFinset.1 hp).1.pos
  obtain ⟨c, hc, hcF⟩ := hradImpl (1 / 4) (by norm_num)
  have key (n : ℕ) (hn : 1 ≤ n) : c ^ 4 * (Nat.fib n : ℝ) ≤ (P : ℝ) ^ 4 := by
    have hm : 0 < Nat.fib n := Nat.fib_pos.2 hn
    have hMStrictBound_2 : ArithmeticAbelianHeightsCondition_11 2 (Nat.fib n * P ^ 2) := dvdDvd_10 hm hP fun l hl hlm hsq =>
      Finset.dvd_prod_of_mem _ (hfin.mem_toFinset.2 ⟨hl, n, hlm, hsq⟩)
    have hle : naturalRadical (Nat.fib n) ^ 2 ≤ Nat.fib n * P ^ 2 :=
      (Nat.pow_le_pow_left (Nat.le_of_dvd (naturalRadicalPos _)
        (naturalRadicalDivisibility (dvd_mul_right _ _) hMStrictBound_2.1.ne')) 2).trans (hfull 2 _ hMStrictBound_2)
    have hle' : ((naturalRadical (Nat.fib n) : ℕ) : ℝ) ^ 2 ≤ (Nat.fib n : ℝ) * (P : ℝ) ^ 2 := by
      exact_mod_cast hle
    have hlowImpl := hcF n hn
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at hlowImpl
    have hx : ((Nat.fib n : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 = (Nat.fib n : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hm' : (0 : ℝ) < (Nat.fib n : ℝ) ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hm'
    calc (Nat.fib n : ℝ) ^ 2 * (c ^ 4 * Nat.fib n)
        = (c * (Nat.fib n : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 := by rw [mul_pow, hx]; ring
      _ ≤ ((naturalRadical (Nat.fib n) : ℕ) : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hlowImpl 4
      _ = (((naturalRadical (Nat.fib n) : ℕ) : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ ((Nat.fib n : ℝ) * (P : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hle' 2
      _ = (Nat.fib n : ℝ) ^ 2 * (P : ℝ) ^ 4 := by ring
  set N := ⌈(P : ℝ) ^ 4 / c ^ 4⌉₊ + 1
  have hN : (P : ℝ) ^ 4 / c ^ 4 < Nat.fib (N + 2) := by
    calc (P : ℝ) ^ 4 / c ^ 4 ≤ ⌈(P : ℝ) ^ 4 / c ^ 4⌉₊ := Nat.le_ceil _
      _ < N := by simp [N]
      _ ≤ Nat.fib (N + 2) := by exact_mod_cast Nat.fib_add_two_strictMono.id_le N
  rw [div_lt_iff₀ (by positivity), mul_comm] at hN
  linarith [key (N + 2) (by omega)]

end Corollaries
