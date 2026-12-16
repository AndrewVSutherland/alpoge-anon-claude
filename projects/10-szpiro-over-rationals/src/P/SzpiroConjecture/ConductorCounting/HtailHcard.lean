module

public import P.SzpiroConjecture.ConductorCounting.CardConditionCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds Real

private theorem valuePos_96 (A B : ℤ) : 0 < natAbsPrimeFactors_2 A B :=
  Finset.prod_pos fun p hp => by
    have hp0 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos
    split_ifs <;> positivity

theorem htailHcard : CorollariesConductorCountCondition_3 := by
  intro hred hMulIdentity_29 f n X Y hX hY A B htail
  obtain ⟨d, A', B', hd, -, -, -, -, hDerivativeIdentity_3, -, hcard⟩ := hred f X Y hX hY A B htail
  set N := natAbsPrimeFactors_2 A' B'
  have hN := valuePos_96 A' B'
  have realInProof_58 : ((d * N : ℕ) : ℝ) ≤ X :=
    calc ((d * N : ℕ) : ℝ) = d * N := by push_cast; rfl
    _ ≤ d ^ 12 * N := by
      gcongr
      exact le_self_pow₀ (by exact_mod_cast hd) (by norm_num)
    _ ≤ X := hDerivativeIdentity_3
  have htwo : (2 : ℝ) ^ (d * N).primeFactors.card ≤ arithmeticExplicitInequalities_3 n * X ^ (1 / ((n : ℝ) + 1)) :=
    (hMulIdentity_29 n (d * N) (Nat.one_le_iff_ne_zero.2 (by positivity))).trans
      (by gcongr)
  calc (3 : ℝ) ^ (natAbsPrimeFactors_2 A B).primeFactors.card
      ≤ 3 ^ (d * N).primeFactors.card := pow_le_pow_right₀ (by norm_num) hcard
    _ ≤ ((2 : ℝ) ^ (d * N).primeFactors.card) ^ 2 := by
      rw [← pow_mul, pow_mul']
      gcongr
      norm_num
    _ ≤ (arithmeticExplicitInequalities_3 n * X ^ (1 / ((n : ℝ) + 1))) ^ 2 := by gcongr
    _ = (arithmeticExplicitInequalities_3 n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)) := by
      rw [mul_pow, ← rpow_mul_natCast (by linarith)]
      congr 2
      push_cast
      ring

end Corollaries.ConductorCount
