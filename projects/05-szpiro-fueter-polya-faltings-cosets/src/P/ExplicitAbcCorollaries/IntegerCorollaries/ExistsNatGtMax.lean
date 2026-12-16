module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimeConditionCondition

@[expose] public section

namespace Corollaries

private theorem natAbsInProof_16 {x : ℤ} (hx : x ≠ 0) (n : ℕ) : ArithmeticAbelianHeightsCondition_11 n (x ^ n).natAbs := by
  refine ⟨Int.natAbs_pos.mpr (pow_ne_zero n hx), fun l hl hdvd => ?_⟩
  rw [Int.natAbs_pow] at hdvd ⊢
  exact pow_dvd_pow_of_dvd (hl.dvd_of_dvd_pow hdvd) n

private theorem gcdEqOne {x y z : ℤ} (h : Int.gcd (Int.gcd x y) z = 1) (n : ℕ) :
    Int.gcd (Int.gcd (x ^ n) (y ^ n)) (z ^ n) = 1 := by
  simp only [Int.gcd_eq_natAbs, Int.natAbs_pow, Int.natAbs_natCast] at h ⊢
  rw [Nat.pow_gcd_pow]
  exact Nat.Coprime.pow n n h

private theorem powBoundInProof_1049 {D t : ℤ} (hD : D ≠ 0) (ht : 2 ≤ |t|) (n : ℕ) :
    (2 : ℝ) ^ n ≤ |(D : ℝ) * ((t ^ n : ℤ) : ℝ)| := by
  have hD' : (1 : ℝ) ≤ |(D : ℝ)| := by exact_mod_cast Int.one_le_abs hD
  have ht' : (2 : ℝ) ≤ |(t : ℝ)| := by exact_mod_cast ht
  rw [Int.cast_pow, abs_mul, abs_pow]
  calc (2 : ℝ) ^ n ≤ |(t : ℝ)| ^ n := pow_le_pow_left₀ (by norm_num) ht' n
    _ ≤ |(D : ℝ)| * |(t : ℝ)| ^ n := le_mul_of_one_le_left (by positivity) hD'

theorem existsNatGtMax_2 : GcdConditionCondition_4 := by
  rintro ⟨K, hK⟩ A B C hA hB hC
  obtain ⟨N, hN⟩ := exists_nat_gt ((K * |(A : ℝ) * B * C| ^ (2 + 1 / 6 : ℝ)) ^ 2)
  refine ⟨max 7 N, fun n hn x y z hxyz hgcd heq => ?_⟩
  have hx : x ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hxyz)
  have hy : y ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hxyz)
  have hz : z ≠ 0 := right_ne_zero_of_mul hxyz
  have hbound := hK A B C (x ^ n) (y ^ n) (z ^ n) n n n (by omega) (by omega) (by omega)
    (by simp [hA, hB, hC, hx, hy, hz]) (gcdEqOne hgcd n) (natAbsInProof_16 hx n)
    (natAbsInProof_16 hy n) (natAbsInProof_16 hz n) heq
  by_contra hNeInProof
  have htwo : 2 ≤ |x| ∨ 2 ≤ |y| ∨ 2 ≤ |z| := by
    by_contra! h
    have := Int.one_le_abs hx
    have := Int.one_le_abs hy
    have := Int.one_le_abs hz
    exact hNeInProof (by rw [abs_mul, abs_mul, show |x| = 1 by omega, show |y| = 1 by omega,
      show |z| = 1     by omega]; rfl)
  set M := max |(A : ℝ) * ((x ^ n : ℤ) : ℝ)|
    (max |(B : ℝ) * ((y ^ n : ℤ) : ℝ)| |(C : ℝ) * ((z ^ n : ℤ) : ℝ)|)
  have hM : (2 : ℝ) ^ n ≤ M := by
    rcases htwo with h | h | h
    · exact (powBoundInProof_1049 hA h n).trans (le_max_left _ _)
    · exact (powBoundInProof_1049 hB h n).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (powBoundInProof_1049 hC h n).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM1 : 1 ≤ M := (one_le_pow₀ (by norm_num)).trans hM
  have hPowEqPowPos_6 : (7 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_left hn
  have hinv : (1 : ℝ) / n ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) hPowEqPowPos_6
  have hexpImpl : (1 : ℝ) / 2 ≤ 1 - (1 + 1 / 6) * ((1 : ℝ) / n + 1 / n + 1 / n) := by linarith
  have hNNRealEqBy : √M ≤ K * |(A : ℝ) * B * C| ^ (2 + 1 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hM1 hexpImpl).trans hbound
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hn2 : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  linarith [(Real.sqrt_le_iff.mp hNNRealEqBy).2]

end Corollaries
