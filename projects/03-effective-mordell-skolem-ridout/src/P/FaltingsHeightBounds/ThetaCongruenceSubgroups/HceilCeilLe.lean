import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.MinFactorialAckCondition

namespace Arithmetic.AbelianHeights

open ThetaEmbeddingBounds

private lemma powBoundInProof_1759 (g E : ℕ) (c D : ℝ) (hc : 1 / (2 : ℝ) ^ E ≤ c)
    (hD : D ≤ 3 ^ g) :
    (6 * g + 4) / c ^ 2 + (6 * D + 1) / c ^ 4 ≤
      (((6 * g + 4) * (2 ^ E) ^ 2 + (6 * 3 ^ g + 1) * (2 ^ E) ^ 4 : ℕ) : ℝ) := by
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have ht : 1 / c ≤ 2 ^ E := by
    rw [one_div_le hc0 (by positivity)]
    exact hc
  have ht0Impl : 0 ≤ 1 / c := by positivity
  have h2 : (1 / c) ^ 2 ≤ ((2 : ℝ) ^ E) ^ 2 := pow_le_pow_left₀ ht0Impl ht 2
  have h4 : (1 / c) ^ 4 ≤ ((2 : ℝ) ^ E) ^ 4 := pow_le_pow_left₀ ht0Impl ht 4
  have hD' : 6 * D + 1 ≤ 6 * (3 : ℝ) ^ g + 1 := by linarith
  rw [div_eq_mul_one_div (6 * (g : ℝ) + 4), div_eq_mul_one_div (6 * D + 1), ← one_div_pow,
    ← one_div_pow]
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
    (mul_le_mul hD' h4 (by positivity) (by positivity))

private lemma powBoundInProof_1104 (g : ℕ) :
    (6 * g + 4) * (2 ^ (2 * g * g + g + 1)) ^ 2 +
        (6 * 3 ^ g + 1) * (2 ^ (2 * g * g + g + 1)) ^ 4 + 1 ≤
      2 ^ (8 * g * g + 6 * g + 8) := by
  set P := 2 ^ (2 * g * g + g + 1) with hP
  have hP1 : 1 ≤ P := Nat.one_le_two_pow
  have hPowEqPowLePowRight_170 : P ^ 2 ≤ P ^ 4 := Nat.pow_le_pow_right hP1 (by norm_num)
  have hg : g < 2 ^ g := Nat.lt_two_pow_self
  have h2g : 2 ^ g ≤ 2 ^ (2 * g) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3g : 3 ^ g ≤ 2 ^ (2 * g) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) g
  have hQ : 1 ≤ 2 ^ (2 * g) * P ^ 4 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hprodImpl : 2 ^ (8 * g * g + 6 * g + 8) = 16 * (2 ^ (2 * g) * P ^ 4) := by
    rw [hP]
    ring
  rw [hprodImpl]
  have e1 : (6 * g + 4) * P ^ 2 ≤ (8 * 2 ^ (2 * g)) * P ^ 4 :=
    Nat.mul_le_mul (by omega) hPowEqPowLePowRight_170
  have e2 : (6 * 3 ^ g + 1) * P ^ 4 ≤ (7 * 2 ^ (2 * g)) * P ^ 4 :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

private lemma addLePow_250 (g : ℕ) : 4 * g + 4 ≤ 2 ^ (g + 2) := by
  induction g with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    omega

private lemma addLePow_60 (g : ℕ) : 8 * g * g + 6 * g + 8 ≤ 2 ^ (4 * g + 4) := by
  induction g with
  | zero => norm_num
  | succ n ih =>
    have h : 2 ^ (4 * (n + 1) + 4) = 16 * 2 ^ (4 * n + 4) := by ring
    rw [h]
    nlinarith

private lemma logBound_6 (g : ℕ) : 8 * g * g + 6 * g + 8 ≤ 2 ^ 2 ^ (g + 2) :=
  (addLePow_60 g).trans
    (Nat.pow_le_pow_right (by norm_num) (addLePow_250 g))

theorem hceilCeilLe : AckConditionExpConditionCondition_3 := by
  intro oneDivPow weierstrassPInProof_16 hFactorialIdentity_5 g
  have hceil : ⌈(6 * (g : ℝ) + 4) / minFactorial g ^ 2 +
      (6 * MulOfNonnegConsEquivTheory.expInProof_53 g + 1) / minFactorial g ^ 4⌉₊ ≤
      (6 * g + 4) * (2 ^ (2 * g * g + g + 1)) ^ 2 +
        (6 * 3 ^ g + 1) * (2 ^ (2 * g * g + g + 1)) ^ 4 :=
    Nat.ceil_le.mpr (powBoundInProof_1759 g _ _ _ (hFactorialIdentity_5 g) (weierstrassPInProof_16 g))
  have htow : 2 ^ (8 * g * g + 6 * g + 8) ≤ 2 ^ 2 ^ 2 ^ (g + 2) :=
    Nat.pow_le_pow_right (by norm_num) (logBound_6 g)
  unfold minFactorial_2 MulOfNonnegConsEquivTheory.dimCondition ackInProof_2
  calc _ ≤ (6 * g + 4) * (2 ^ (2 * g * g + g + 1)) ^ 2 +
        (6 * 3 ^ g + 1) * (2 ^ (2 * g * g + g + 1)) ^ 4 + 1 := by omega
    _ ≤ 2 ^ (8 * g * g + 6 * g + 8) := powBoundInProof_1104 g
    _ ≤ 2 ^ 2 ^ 2 ^ (g + 2) := htow
    _ ≤ ack 4 (g + 5) := oneDivPow g

end Arithmetic.AbelianHeights

