module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.IocConditionCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries

open AbcStatement Corollaries

namespace IocConditionCondition

theorem iocBound_11 (hB : NaturalRadicalCondition_5) (hR : NaturalRadicalCondition_4) (n k : ℕ) :
    (∏ m ∈ Finset.Ioc n (n + k), primeFactorsFactorization_2 m) * naturalRadical (∏ m ∈ Finset.Ioc n (n + k), m) ^ 2 ≤
      (∏ m ∈ Finset.Ioc n (n + k), m) ^ 2 := by
  have h1 : (∏ m ∈ Finset.Ioc n (n + k), primeFactorsFactorization_2 m) *
      (∏ m ∈ Finset.Ioc n (n + k), naturalRadical m) ^ 2 ≤ (∏ m ∈ Finset.Ioc n (n + k), m) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun m hm => hB m ?_
    exact lt_of_le_of_lt (Nat.zero_le n) (Finset.mem_Ioc.mp hm).1
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2)) h1
  exact hR _ id

theorem iocLePow (n k : ℕ) (hn : 1 ≤ n) :
    ∏ m ∈ Finset.Ioc n (n + k), m ≤ ((1 + k) * n) ^ k := by
  have h := Finset.prod_le_pow_card (Finset.Ioc n (n + k)) (fun m => m) ((1 + k) * n)
    (fun m hm => by
      have := (Finset.mem_Ioc.mp hm).2
      nlinarith)
  simpa [Nat.card_Ioc] using h

theorem powIdentity_267 (n : ℝ) (hn : 0 < n) (k : ℕ) (ε : ℝ) :
    (n ^ ((k : ℝ) - 1 - ε / 2)) ^ 2 * n ^ (2 + ε) = n ^ (2 * k) := by
  rw [← Real.rpow_natCast (n ^ _), ← Real.rpow_mul hn.le, ← Real.rpow_add hn,
    ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

end IocConditionCondition

open IocConditionCondition in
theorem iocInProof_3 : IocConditionCondition := by
  intro hB hR hS k hk ε hε
  obtain ⟨c, hc, hcnImpl⟩ := hS k hk (ε / 2) (by positivity)
  refine ⟨((1 + k : ℝ) ^ (2 * k)) / c ^ 2, fun n hn => ?_⟩
  have hn0Impl : (0 : ℝ) < n := by exact_mod_cast hn
  set P := ∏ m ∈ Finset.Ioc n (n + k), m
  set x : ℝ := (n : ℝ) ^ ((k : ℝ) - 1 - ε / 2) with hx
  have hradImpl := hcnImpl n hn
  have hR0Impl : (0 : ℝ) < naturalRadical P := lt_of_lt_of_le (by positivity) hradImpl
  have hmainImpl : ((∏ m ∈ Finset.Ioc n (n + k), primeFactorsFactorization_2 m : ℕ) : ℝ) * (naturalRadical P : ℝ) ^ 2 ≤
      (P : ℝ) ^ 2 := by exact_mod_cast iocBound_11 hB hR n k
  have hPle : (P : ℝ) ≤ ((1 + k) * n : ℝ) ^ k := by exact_mod_cast iocLePow n k hn
  have hP2 : (P : ℝ) ^ 2 ≤ ((1 + k : ℝ) ^ (2 * k)) / c ^ 2 * (n : ℝ) ^ (2 + ε) * (c * x) ^ 2 := by
    calc (P : ℝ) ^ 2 ≤ (((1 + k) * n : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) hPle 2
      _ = (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) := by
        rw [← pow_mul, mul_pow, mul_comm k 2]
      _ = ((1 + k : ℝ) ^ (2 * k)) / c ^ 2 * (n : ℝ) ^ (2 + ε) * (c * x) ^ 2 := by
        rw [← powIdentity_267 (n : ℝ) hn0Impl k ε, ← hx]
        field_simp
  have hcx : (c * x) ^ 2 ≤ (naturalRadical P : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hradImpl 2
  have hfin : ((∏ m ∈ Finset.Ioc n (n + k), primeFactorsFactorization_2 m : ℕ) : ℝ) * (naturalRadical P : ℝ) ^ 2 ≤
      ((1 + k : ℝ) ^ (2 * k)) / c ^ 2 * (n : ℝ) ^ (2 + ε) * (naturalRadical P : ℝ) ^ 2 :=
    hmainImpl.trans (hP2.trans (mul_le_mul_of_nonneg_left hcx (by positivity)))
  have := le_of_mul_le_mul_right hfin (pow_pos hR0Impl 2)
  simpa using this

end Arithmetic.IntegerAbcCorollaries
