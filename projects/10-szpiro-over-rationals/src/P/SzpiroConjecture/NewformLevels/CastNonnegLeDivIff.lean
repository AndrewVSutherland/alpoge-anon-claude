module

public import P.SzpiroConjecture.NewformLevels.ComputableCondition
import P.SzpiroConjecture.NewformLevels.NormLeExp

@[expose] public section

namespace Corollaries

private lemma expLePow_2 (k : ℕ) : Real.exp k ≤ 3 ^ k := by
  rw [← mul_one (k : ℝ), Real.exp_nat_mul]
  have := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at this ⊢; linarith) k

private lemma addEqOne_33 (A n : ℕ) : 0 < corollariesInProof_179 A n ∧
    corollariesInProof_179 A n ≤ 1 / 2 ∧
    6 * ((A : ℝ) + 1) * ((n : ℝ) + 1) * corollariesInProof_179 A n = 1 := by
  have hA0Impl : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpos : 0 < 6 * ((A : ℝ) + 1) * ((n : ℝ) + 1) := by positivity
  refine ⟨by rw [corollariesInProof_179]; positivity, ?_, by rw [corollariesInProof_179]; field_simp⟩
  rw [corollariesInProof_179, div_le_div_iff₀ hpos (by norm_num)]
  nlinarith [mul_nonneg hA0Impl hn0Impl]

private lemma subLeAdd_26 (A n : ℕ) :
    (1 - corollariesInProof_179 A n / (4 - corollariesInProof_179 A n)) /
      (1 - (1 - corollariesInProof_179 A n / (4 - corollariesInProof_179 A n))) ≤
      24 * ((A : ℝ) + 1) * ((n : ℝ) + 1) := by
  obtain ⟨hη, hOneBound_22, isNilpotentCoeff_2⟩ := addEqOne_33 A n
  generalize corollariesInProof_179 A n = η at hη hOneBound_22 isNilpotentCoeff_2 ⊢
  have hSubIdentity_5 : 4 - η ≠ 0 := by linarith
  have hMulEqMulNegOfNegOfPos : (1 - η / (4 - η)) / (1 - (1 - η / (4 - η))) * η = 4 - 2 * η := by
    rw [sub_sub_cancel]
    field_simp
    ring
  generalize (1 - η / (4 - η)) / (1 - (1 - η / (4 - η))) = k at hMulEqMulNegOfNegOfPos ⊢
  nlinarith

private lemma expLePow_29 (A n : ℕ) :
    (1 / ((n : ℝ) + 1) / 2 * corollariesInProof_179 A n /
      (16 * (Real.exp 25 * Real.exp 25) * ((A : ℝ) + 1)))⁻¹ ≤
      192 * 3 ^ 50 * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
  have hA0Impl : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hExpEqBy_42 : Real.exp 25 ≤ 3 ^ 25 := by
    have := expLePow_2 25
    rwa [Nat.cast_ofNat] at this
  have hLamEqZeroLe : Real.exp 25 * Real.exp 25 ≤ 3 ^ 50 := by
    calc Real.exp 25 * Real.exp 25 ≤ (3 : ℝ) ^ 25 * 3 ^ 25 :=
          mul_le_mul hExpEqBy_42 hExpEqBy_42 (Real.exp_pos _).le (by positivity)
      _ = 3 ^ 50 := by norm_num
  have heq : (1 / ((n : ℝ) + 1) / 2 * corollariesInProof_179 A n /
      (16 * (Real.exp 25 * Real.exp 25) * ((A : ℝ) + 1)))⁻¹ =
      192 * (Real.exp 25 * Real.exp 25) * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
    rw [corollariesInProof_179]
    field_simp
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hLamEqZeroLe (by norm_num)) (by positivity)) (by positivity)

private lemma expBound_193 (A n : ℕ) :
    Real.exp (3 * ((A : ℝ) + 1 + 1 + ((A : ℝ) + 1) ^ 2) + 6 + 3 ^ 25 *
      (192 * 3 ^ 50 * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) ^
        (24 * ((A : ℝ) + 1) * ((n : ℝ) + 1))) ≤ corollariesInProof_116 A n := by
  have hK : 24 * ((A : ℝ) + 1) * ((n : ℝ) + 1) = ((24 * (A + 1) * (n + 1) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hK, Real.rpow_natCast, corollariesInProof_116, Nat.cast_pow, Nat.cast_ofNat]
  convert expLePow_2 (3 * ((A + 1) + 1 + (A + 1) ^ 2) + 6 +
      3 ^ 25 * (192 * 3 ^ 50 * (A + 1) ^ 2 * (n + 1) ^ 2) ^ (24 * (A + 1) * (n + 1))) using 2
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

theorem castNonnegLeDivIff : CorollariesCondition_130 := by
  intro A n G m hm hG hz h4 hA s hs
  have hA0Impl : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hn : 1 ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  obtain ⟨hη, hOneBound_22, isNilpotentCoeff_2⟩ := addEqOne_33 A n
  have hAddBound_36 : 6 * ((A : ℝ) + 1) * corollariesInProof_179 A n ≤ 1 / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hQ1Impl : (1 : ℝ) ≤ 192 * 3 ^ 50 * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by linarith))) (one_le_pow₀ hn)
  have hbound := normLeExp_22 (by linarith) hm hη hOneBound_22 (by positivity)
    (by rw [div_le_one (by linarith)]; exact hn) hAddBound_36 hQ1Impl (expLePow_29 A n)
    (subLeAdd_26 A n) hG hz h4 (fun s h0 h12 => (hA s h0 h12).trans
      (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg s.im]))) hs
  rw [show 1 / ((n : ℝ) + 1) * m = m / ((n : ℝ) + 1) by ring] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (expBound_193 A n) (Real.exp_pos _).le)

end Corollaries
