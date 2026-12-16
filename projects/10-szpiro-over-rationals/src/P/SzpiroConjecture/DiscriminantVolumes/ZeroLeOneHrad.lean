module

public import P.SzpiroConjecture.DiscriminantVolumes.ComputableMaxCondition

@[expose] public section

namespace Corollaries.ConductorCountBounds

open AbcStatement Real

private theorem cLePow_13 {c M : ℝ} (hc : 0 < c)
    (h : c ≤ M * c ^ ((6 : ℝ) / 7)) : c ≤ M ^ 7 := by
  have hsplit : c = c ^ ((1 : ℝ) / 7) * c ^ ((6 : ℝ) / 7) := by
    rw [← rpow_add hc]; norm_num
  have oneLeExpExp : c ^ ((1 : ℝ) / 7) ≤ M := by
    nth_rw 1 [hsplit] at h
    exact le_of_mul_le_mul_right h (rpow_pos_of_pos hc _)
  calc c = (c ^ ((1 : ℝ) / 7)) ^ 7 := by
        rw [← rpow_natCast, ← rpow_mul hc.le]; norm_num
    _ ≤ M ^ 7 := pow_le_pow_left₀ (rpow_nonneg hc.le _) oneLeExpExp 7

theorem zeroLeOneHrad : CorollariesCondition_189 := by
  intro K hK L hL a b ha hb hab hradImpl
  have hc : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by positivity
  have habc := hK 34 a b (a + b) ha hb hab rfl
  rw [show (1 : ℝ) + 1 / ((34 : ℕ) + 1 : ℝ) = 36 / 35 by norm_num] at habc
  have hL0Impl : 0 ≤ L := zero_le_one.trans hL
  have hrad' : (naturalRadical (a * b * (a + b)) : ℝ) ^ ((36 : ℝ) / 35) ≤
      L ^ ((36 : ℝ) / 35) * ((a + b : ℕ) : ℝ) ^ ((6 : ℝ) / 7) := by
    calc (naturalRadical (a * b * (a + b)) : ℝ) ^ ((36 : ℝ) / 35)
        ≤ (L * ((a + b : ℕ) : ℝ) ^ ((5 : ℝ) / 6)) ^ ((36 : ℝ) / 35) :=
          rpow_le_rpow (Nat.cast_nonneg _) hradImpl (by norm_num)
      _ = L ^ ((36 : ℝ) / 35) * ((a + b : ℕ) : ℝ) ^ ((6 : ℝ) / 7) := by
          rw [mul_rpow hL0Impl (rpow_nonneg hc.le _), ← rpow_mul hc.le]; norm_num
  have hmainImpl : ((a + b : ℕ) : ℝ) ≤ ((K 34 : ℝ) * L ^ ((36 : ℝ) / 35)) ^ 7 := by
    refine cLePow_13 hc ?_
    calc ((a + b : ℕ) : ℝ) ≤ (K 34 : ℝ) * (naturalRadical (a * b * (a + b)) : ℝ) ^ ((36 : ℝ) / 35) := habc
      _ ≤ (K 34 : ℝ) * (L ^ ((36 : ℝ) / 35) * ((a + b : ℕ) : ℝ) ^ ((6 : ℝ) / 7)) :=
          mul_le_mul_of_nonneg_left hrad' (Nat.cast_nonneg _)
      _ = (K 34 : ℝ) * L ^ ((36 : ℝ) / 35) * ((a + b : ℕ) : ℝ) ^ ((6 : ℝ) / 7) := by ring
  calc ((a + b : ℕ) : ℝ) ≤ ((K 34 : ℝ) * L ^ ((36 : ℝ) / 35)) ^ 7 := hmainImpl
    _ = (K 34 : ℝ) ^ 7 * L ^ ((36 : ℝ) / 5) := by
        rw [mul_pow, ← rpow_natCast (L ^ _), ← rpow_mul hL0Impl]; norm_num
    _ ≤ (K 34 : ℝ) ^ 7 * L ^ 8 := by
        gcongr
        rw [← rpow_natCast]
        exact rpow_le_rpow_of_exponent_le hL (by norm_num)

end Corollaries.ConductorCountBounds
