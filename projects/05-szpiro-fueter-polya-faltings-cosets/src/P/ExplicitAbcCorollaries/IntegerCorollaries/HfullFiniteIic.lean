module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimeConditionCondition

@[expose] public section

namespace Corollaries

open AbcStatement

private lemma fLePow_2 {c F r : ℝ} (hc : 0 < c) (hF : 0 < F)
    (hlowImpl : c * F ^ (1 - (1 / 4) : ℝ) ≤ r) (hupImpl : r ^ 2 ≤ F) : F ≤ c⁻¹ ^ 4 := by
  set x : ℝ := F ^ (1 / 4 : ℝ) with hxdef
  have hx : 0 < x := Real.rpow_pos_of_pos hF _
  have hPowLeX_3 : x ^ 4 = F := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul hF.le]; norm_num
  have hx3 : F ^ (1 - (1 / 4) : ℝ) = x ^ 3 := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul hF.le]; norm_num
  rw [hx3] at hlowImpl
  have hsq : (c * x ^ 3) ^ 2 ≤ x ^ 4 :=
    (pow_le_pow_left₀ (by positivity) hlowImpl 2).trans (hPowLeX_3 ▸ hupImpl)
  have hSqrtEqSqrtNonneg : (c * x) ^ 2 * x ^ 4 ≤ 1 * x ^ 4 := by
    linarith [show (c * x ^ 3) ^ 2 = (c * x) ^ 2 * x ^ 4 by ring]
  have hcx : c * x ≤ 1 := by nlinarith [le_of_mul_le_mul_right hSqrtEqSqrtNonneg (pow_pos hx 4), mul_pos hc hx]
  have hxc : x ≤ c⁻¹ := by rw [← one_div, le_div_iff₀ hc]; linarith
  rw [← hPowLeX_3]
  exact pow_le_pow_left₀ hx.le hxc 4

theorem hfullFiniteIic : CorollariesCondition_271 := by
  intro hfull hradImpl
  obtain ⟨c, hc, hb⟩ := hradImpl (1 / 4) (by norm_num)
  refine (Set.finite_Iic (⌈c⁻¹ ^ 4⌉₊ + 1)).subset fun n hn => ?_
  have hpos : 0 < Nat.fib n := hn.1
  have hn1 : 1 ≤ n := Nat.fib_pos.mp hpos
  have hupImpl : naturalRadical (Nat.fib n) ^ 2 ≤ Nat.fib n := hfull 2 _ hn
  have hle := fLePow_2 hc (by exact_mod_cast hpos) (hb n hn1)
    (by exact_mod_cast hupImpl)
  have hceil : Nat.fib n ≤ ⌈c⁻¹ ^ 4⌉₊ := by exact_mod_cast hle.trans (Nat.le_ceil _)
  have := Nat.le_fib_add_one n
  simp only [Set.mem_Iic]
  omega

end Corollaries
