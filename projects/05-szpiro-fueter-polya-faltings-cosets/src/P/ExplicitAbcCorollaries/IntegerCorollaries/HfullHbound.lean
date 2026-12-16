module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimeConditionCondition

public section

namespace Corollaries

private theorem powBoundInProof_1136 (hfull : NaturalRadicalCondition_2) {a : ℕ} (ha : 2 ≤ a)
    {b : ℤ} {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : PrimeCondition_6 ((a : ℤ) ^ n + b).natAbs)
    (hradImpl : c * (a : ℝ) ^ ((n : ℝ) * (1 - 1 / 4)) ≤ naturalRadicalNatAbs ((a : ℤ) ^ n + b)) :
    (a : ℝ) ^ n ≤ ((1 + |(b : ℝ)|) / c ^ 2) ^ 2 := by
  set t : ℝ := (a : ℝ) ^ ((n : ℝ) / 4) with ht
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have ht1Impl : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ a)) (by positivity)
  have hpowImpl (k : ℕ) : t ^ k = (a : ℝ) ^ ((n : ℝ) / 4 * k) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul ha0]
  have h4 : (a : ℝ) ^ n = t ^ 4 := by
    rw [hpowImpl, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have h3 : c * t ^ 3 ≤ naturalRadicalNatAbs ((a : ℤ) ^ n + b) := by
    convert hradImpl using 3
    rw [hpowImpl]
    congr 1
    push_cast
    ring
  have hsq : (naturalRadicalNatAbs ((a : ℤ) ^ n + b) : ℝ) ^ 2 ≤ t ^ 4 * (1 + |(b : ℝ)|) := by
    have hle : (naturalRadicalNatAbs ((a : ℤ) ^ n + b) : ℝ) ^ 2 ≤ (((a : ℤ) ^ n + b).natAbs : ℝ) := by
      exact_mod_cast hfull 2 _ hn
    rw [Nat.cast_natAbs, Int.cast_abs] at hle
    push_cast at hle
    have hb := abs_add_le ((a : ℝ) ^ n) (b : ℝ)
    rw [abs_of_nonneg (pow_nonneg ha0 n), h4] at hb
    rw [h4] at hle
    nlinarith [abs_nonneg (b : ℝ), one_le_pow₀ (n := 4) ht1Impl]
  have idealMembershipAddBound : 0 < t ^ 4 := by positivity
  have hct : c ^ 2 * t ^ 2 ≤ 1 + |(b : ℝ)| := by
    have h6Impl : (c * t ^ 3) ^ 2 ≤ t ^ 4 * (1 + |(b : ℝ)|) :=
      (pow_le_pow_left₀ (by positivity) h3 2).trans hsq
    have : t ^ 4 * (c ^ 2 * t ^ 2) ≤ t ^ 4 * (1 + |(b : ℝ)|) := by nlinarith
    exact le_of_mul_le_mul_left this idealMembershipAddBound
  have ht2Impl : t ^ 2 ≤ (1 + |(b : ℝ)|) / c ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [h4, show t ^ 4 = (t ^ 2) ^ 2 by ring]
  exact pow_le_pow_left₀ (by positivity) ht2Impl 2

theorem hfullHbound : CorollariesCondition_206 := by
  intro hfull hradImpl a ha b hb
  obtain ⟨c, hc, hbound⟩ := hradImpl a ha b hb (1 / 4) (by norm_num)
  refine (Set.finite_Iic ⌈((1 + |(b : ℝ)|) / c ^ 2) ^ 2⌉₊).subset fun n hn => ?_
  have hNeInProof : (a : ℤ) ^ n + b ≠ 0 := Int.natAbs_pos.mp hn.1
  have hle := powBoundInProof_1136 hfull ha hc hn (hbound n hNeInProof)
  have hlt : (n : ℝ) < (a : ℝ) ^ n :=
    calc (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      _ ≤ (a : ℝ) ^ n := pow_le_pow_left₀ zero_le_two (by exact_mod_cast ha) n
  exact Nat.cast_le.mp ((hlt.trans_le hle).le.trans (Nat.le_ceil _))

end Corollaries
