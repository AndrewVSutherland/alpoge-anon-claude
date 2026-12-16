module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ComputableCondition3
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.IocMemIoc

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement Corollaries Arithmetic.IntegerAbcCorollaries Arithmetic.IntegerAbcCorollaries.IocConditionCondition

namespace IocConditionCondition_2

theorem szpiroConjectureEqRoot (k j : ℕ) :
    (k : ℝ) - 1 - 1 / (((2 * j + 1 : ℕ) : ℝ) + 1) = (k : ℝ) - 1 - 1 / ((j : ℝ) + 1) / 2 := by
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  push_cast
  field_simp
  ring

theorem naturalRadicalPos (m : ℕ) : 0 < naturalRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

end IocConditionCondition_2

open IocConditionCondition_2 in
theorem iocNaturalRadical : IocConditionCondition_2 := by
  intro hB hR c hc k hk j n hn
  set ε : ℝ := 1 / ((j : ℝ) + 1)
  have hn0Impl : (0 : ℝ) < n := by exact_mod_cast hn
  set P := ∏ m ∈ Finset.Ioc n (n + k), m
  set x : ℝ := (n : ℝ) ^ ((k : ℝ) - 1 - ε / 2) with hx
  set C : ℝ := (c k (2 * j + 1) : ℝ) with hC
  have hradImpl : x ≤ C * (naturalRadical P : ℝ) := by
    have := hc k hk (2 * j + 1) n hn
    rwa [szpiroConjectureEqRoot] at this
  have hR0Impl : (0 : ℝ) < naturalRadical P := by exact_mod_cast naturalRadicalPos P
  have hmainImpl : ((∏ m ∈ Finset.Ioc n (n + k), primeFactorsFactorization_2 m : ℕ) : ℝ) * (naturalRadical P : ℝ) ^ 2 ≤
      (P : ℝ) ^ 2 := by exact_mod_cast iocBound_11 hB hR n k
  have hPle : (P : ℝ) ≤ ((1 + k) * n : ℝ) ^ k := by exact_mod_cast iocLePow n k hn
  have hx0 : 0 ≤ x := by positivity
  have hP2 : (P : ℝ) ^ 2 ≤ (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * x ^ 2 := by
    calc (P : ℝ) ^ 2 ≤ (((1 + k) * n : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) hPle 2
      _ = (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) := by
        rw [← pow_mul, mul_pow, mul_comm k 2]
      _ = (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * x ^ 2 := by
        rw [← powIdentity_267 (n : ℝ) hn0Impl k ε, ← hx]
        ring
  have hcx : x ^ 2 ≤ (C * (naturalRadical P : ℝ)) ^ 2 := pow_le_pow_left₀ hx0 hradImpl 2
  have hfin : ((∏ m ∈ Finset.Ioc n (n + k), primeFactorsFactorization_2 m : ℕ) : ℝ) * (naturalRadical P : ℝ) ^ 2 ≤
      ((arithmeticExplicitInequalities_30 c k j : ℕ) : ℝ) * (n : ℝ) ^ (2 + ε) * (naturalRadical P : ℝ) ^ 2 := by
    refine hmainImpl.trans (hP2.trans ?_)
    have : ((arithmeticExplicitInequalities_30 c k j : ℕ) : ℝ) = C ^ 2 * (k + 1 : ℝ) ^ (2 * k) := by
      simp [arithmeticExplicitInequalities_30, hC]
    rw [this]
    calc (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * x ^ 2
        ≤ (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * (C * (naturalRadical P : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hcx (by positivity)
      _ = C ^ 2 * (k + 1 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * (naturalRadical P : ℝ) ^ 2 := by ring
  have := le_of_mul_le_mul_right hfin (pow_pos hR0Impl 2)
  simpa using this

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
