module

public import P.ResidueBoxFamilies.GaloisShiftParameters.ComapIffValuation

@[expose] public section

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.FlatCondition

open ArtinLSeries ArtinLSeries.GaloisConjugateShifts

theorem galBound (A x : ℝ) : 10 ≤ galInProof_2 A x := by
  unfold galInProof_2; omega

theorem logbEqPow {A x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ ((2 * A + 7) * Real.logb 2 x) = x ^ (2 * A + 7) := by
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx]

theorem powLeGal {A x : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x) :
    2 ^ 10 * x ^ (2 * A + 7) ≤ (2 : ℝ) ^ galInProof_2 A x := by
  have hy : 0 ≤ (2 * A + 7) * Real.logb 2 x :=
    mul_nonneg (by linarith) (Real.logb_nonneg (by norm_num) hx)
  have h1 : x ^ (2 * A + 7) ≤ (2 : ℝ) ^ (⌈(2 * A + 7) * Real.logb 2 x⌉₊ : ℝ) := by
    rw [← logbEqPow (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  rw [Real.rpow_natCast] at h1
  unfold galInProof_2
  rw [pow_add]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) ⌈(2 * A + 7) * Real.logb 2 x⌉₊]

theorem galLePow {A x : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x) :
    (2 : ℝ) ^ galInProof_2 A x ≤ 2 ^ 11 * x ^ (2 * A + 7) := by
  have hy : 0 ≤ (2 * A + 7) * Real.logb 2 x :=
    mul_nonneg (by linarith) (Real.logb_nonneg (by norm_num) hx)
  have h1 : (2 : ℝ) ^ (⌈(2 * A + 7) * Real.logb 2 x⌉₊ : ℝ) ≤ 2 * x ^ (2 * A + 7) := by
    rw [← logbEqPow (by linarith)]
    calc (2 : ℝ) ^ (⌈(2 * A + 7) * Real.logb 2 x⌉₊ : ℝ) ≤ (2 : ℝ) ^ ((2 * A + 7) * Real.logb 2 x + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one hy).le
      _ = 2 * (2 : ℝ) ^ ((2 * A + 7) * Real.logb 2 x) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
  rw [Real.rpow_natCast] at h1
  unfold galInProof_2
  rw [pow_add]
  have : (2 : ℝ) ^ 11 = 2 * 2 ^ 10 := by norm_num
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) 10]

theorem galLeLogb {A x : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x) :
    (galInProof_2 A x : ℝ) ≤ (2 * A + 7) * Real.logb 2 x + 11 := by
  have hy : 0 ≤ (2 * A + 7) * Real.logb 2 x :=
    mul_nonneg (by linarith) (Real.logb_nonneg (by norm_num) hx)
  unfold galInProof_2
  push_cast
  linarith [Nat.ceil_lt_add_one hy]

end ArtinLSeries.GaloisConjugateShifts.FlatCondition
