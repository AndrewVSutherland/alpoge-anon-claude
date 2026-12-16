module

public import P.AbcPolynomialMethod.AbcStatements.MaxConditionCondition

@[expose] public section

namespace Corollaries

private lemma valuePos_64 (x k : ℤ) : 0 < natAbsPrimeFactors x k := by
  unfold natAbsPrimeFactors
  refine Finset.prod_pos fun p hp => ?_
  have := Nat.pos_of_mem_primeFactors hp
  split_ifs
  · positivity
  · exact this

private lemma maxBound_151 (x y : ℤ) (h : x ^ 3 ≠ y ^ 2) :
    (1 : ℝ) ≤ ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) := by
  have hk : (1 : ℤ) ≤ |x ^ 3 - y ^ 2| := Int.one_le_abs (sub_ne_zero.2 h)
  have : (1 : ℤ) ≤ max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| := le_max_of_le_right hk
  exact_mod_cast this

theorem maxMaxBound : MaxConditionCondition_9 := by
  intro C hC x y hNeInProof hred
  have h := hC 1 x y hNeInProof hred
  set M : ℝ := ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ)
  set Q : ℝ := (natAbsPrimeFactors x (x ^ 3 - y ^ 2) : ℝ) with hQEqAdd
  have hM1 : 1 ≤ M := maxBound_151 x y hNeInProof
  have hQ1Impl : 1 ≤ Q := by
    have h0 : 1 ≤ natAbsPrimeFactors x (x ^ 3 - y ^ 2) := valuePos_64 _ _
    rw [hQEqAdd]
    exact_mod_cast h0
  have hAevalGtElim : 0 ≤ Q := by linarith
  have he : (6 + 1 / (((1 : ℕ) : ℝ) + 1)) = (13 / 2 : ℝ) := by norm_num
  rw [he] at h
  have hcomapImpl : (1 : ℝ) ≤ (C 1 : ℝ) := by
    rcases Nat.eq_zero_or_pos (C 1) with h0 | hpos
    · rw [h0, Nat.cast_zero, zero_mul] at h
      linarith
    · exact_mod_cast hpos
  have hC0Impl : (0 : ℝ) ≤ (C 1 : ℝ) := by linarith
  have he1 : ((1 : ℝ) - 5 * (1 / 50)) / 6 = 3 / 20 := by norm_num
  have he2Impl : (1 : ℝ) + 1 / 50 = 51 / 50 := by norm_num
  rw [he1, he2Impl]
  have hQp : (0 : ℝ) ≤ Q ^ (13 / 2 : ℝ) := Real.rpow_nonneg hAevalGtElim _
  calc M ^ (3 / 20 : ℝ) ≤ ((C 1 : ℝ) * Q ^ (13 / 2 : ℝ)) ^ (3 / 20 : ℝ) :=
        Real.rpow_le_rpow (by linarith) h (by norm_num)
    _ = (C 1 : ℝ) ^ (3 / 20 : ℝ) * Q ^ (39 / 40 : ℝ) := by
        rw [Real.mul_rpow hC0Impl hQp, ← Real.rpow_mul hAevalGtElim]
        norm_num
    _ ≤ (C 1 : ℝ) * Q ^ (51 / 50 : ℝ) := by
        apply mul_le_mul
        · calc (C 1 : ℝ) ^ (3 / 20 : ℝ) ≤ (C 1 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hcomapImpl (by norm_num)
            _ = (C 1 : ℝ) := Real.rpow_one _
        · exact Real.rpow_le_rpow_of_exponent_le hQ1Impl (by norm_num)
        · exact Real.rpow_nonneg hAevalGtElim _
        · exact hC0Impl

end Corollaries
