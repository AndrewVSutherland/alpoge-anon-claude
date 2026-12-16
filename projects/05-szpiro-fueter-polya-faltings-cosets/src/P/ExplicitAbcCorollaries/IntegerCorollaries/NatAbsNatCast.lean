module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.ArithmeticExplicitInequalities

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement Corollaries

namespace ArithmeticExplicitInequalities_17

private lemma onePosAbsurd (k : ℕ) : ArithmeticAbelianHeightsCondition_11 k 1 :=
  ⟨Nat.one_pos, fun _ hl hdvd => absurd hdvd hl.not_dvd_one⟩

private lemma szpiroConjectureEqRoot :
    (1 - (1 + 1 / 10) * ((1 : ℝ) / (3 : ℕ) + 1 / (2 : ℕ) + 1 / (100 : ℕ))) = 217 / 3000 := by
  norm_num

private lemma addIdentity_902 :
    (1 - (1 + 1 / 10) * ((1 : ℝ) / (2 : ℕ) + 1 / (3 : ℕ) + 1 / (100 : ℕ))) = 217 / 3000 := by
  norm_num

private lemma nLePow_20 {K n : ℕ} (h : (n : ℝ) ^ (217 / 3000 : ℝ) ≤ K) : n ≤ (K + 1) ^ 14 := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have h1 : (n : ℝ) ≤ ((K : ℝ) + 1) ^ (14 : ℕ) := by
    calc (n : ℝ) = ((n : ℝ) ^ (217 / 3000 : ℝ)) ^ ((217 / 3000 : ℝ)⁻¹) :=
          (Real.rpow_rpow_inv h0 (by norm_num)).symm
      _ ≤ ((K : ℝ) + 1) ^ ((217 / 3000 : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ ≤ ((K : ℝ) + 1) ^ (14 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
      _ = ((K : ℝ) + 1) ^ (14 : ℕ) := by norm_cast
  exact_mod_cast h1

private lemma powLeK_4 {K : ℝ} (hK : GcdNatAbsCondition (1 / 10) K) {n : ℕ}
    (hn : PrimeCondition_6 n) (hm : ArithmeticAbelianHeightsCondition_11 3 (n + 1)) : (n : ℝ) ^ (217 / 3000 : ℝ) ≤ K := by
  have hpos : (n : ℤ) ≠ 0 := by exact_mod_cast hn.1.ne'
  have hNormEqLtOfLeOfLt_3 : ((n + 1 : ℕ) : ℤ) ≠ 0 := by positivity
  have h := hK 1 (-1) 1 ((n + 1 : ℕ) : ℤ) (n : ℤ) 1 3 2 100 (by norm_num) (by norm_num)
    (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hNormEqLtOfLeOfLt_3) hpos) one_ne_zero)
    (by simp) (by rw [Int.natAbs_natCast]; exact hm) (by rw [Int.natAbs_natCast]; exact hn)
    (by simpa using onePosAbsurd 100) (by push_cast; ring)
  have hM : (n : ℝ) ≤ max |((1 : ℤ) : ℝ) * (((n + 1 : ℕ) : ℤ) : ℝ)|
      (max |((-1 : ℤ) : ℝ) * ((n : ℤ) : ℝ)| |((1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)|) := by
    refine le_trans (le_of_eq ?_) (le_trans (le_max_left _ _) (le_max_right _ _))
    push_cast
    rw [neg_one_mul, abs_neg, abs_of_nonneg (by positivity)]
  have hC : |((1 : ℤ) : ℝ) * ((-1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)| ^ (2 + 1 / 10 : ℝ) = 1 := by norm_num
  rw [szpiroConjectureEqRoot, hC, mul_one] at h
  exact le_trans (Real.rpow_le_rpow (by positivity) hM (by norm_num)) h

private lemma powLeK_3 {K : ℝ} (hK : GcdNatAbsCondition (1 / 10) K) {m : ℕ}
    (hn : PrimeCondition_6 (m + 1)) (hm : ArithmeticAbelianHeightsCondition_11 3 m) : ((m + 1 : ℕ) : ℝ) ^ (217 / 3000 : ℝ) ≤ K := by
  have hpos : (m : ℤ) ≠ 0 := by exact_mod_cast hm.1.ne'
  have hNormEqLtOfLeOfLt_3 : ((m + 1 : ℕ) : ℤ) ≠ 0 := by positivity
  have h := hK 1 (-1) 1 ((m + 1 : ℕ) : ℤ) (m : ℤ) 1 2 3 100 (by norm_num) (by norm_num)
    (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hNormEqLtOfLeOfLt_3) hpos) one_ne_zero)
    (by simp) (by rw [Int.natAbs_natCast]; exact hn) (by rw [Int.natAbs_natCast]; exact hm)
    (by simpa using onePosAbsurd 100) (by push_cast; ring)
  have hM : ((m + 1 : ℕ) : ℝ) ≤ max |((1 : ℤ) : ℝ) * (((m + 1 : ℕ) : ℤ) : ℝ)|
      (max |((-1 : ℤ) : ℝ) * ((m : ℤ) : ℝ)| |((1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)|) := by
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    push_cast
    rw [one_mul, abs_of_nonneg (by positivity)]
  have hC : |((1 : ℤ) : ℝ) * ((-1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)| ^ (2 + 1 / 10 : ℝ) = 1 := by norm_num
  rw [addIdentity_902, hC, mul_one] at h
  exact le_trans (Real.rpow_le_rpow (by positivity) hM (by norm_num)) h

end ArithmeticExplicitInequalities_17

open ArithmeticExplicitInequalities_17 in
theorem natAbsNatCast : ArithmeticExplicitInequalities_17 := by
  intro K hK n m hn hm hnm
  rcases hnm with rfl | rfl
  · exact nLePow_20 (powLeK_4 hK hn hm)
  · exact nLePow_20 (powLeK_3 hK hn hm)

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
