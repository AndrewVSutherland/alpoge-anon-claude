module
public import P.ExplicitAbcCorollaries.PrimrecConstants.ComputableCondition3
public import P.ExplicitAbcCorollaries.IntegerCorollaries.NaturalRadicalPrimeFactorsPow

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement Corollaries Arithmetic.IntegerAbcCorollaries

namespace FibConditionCondition_2

theorem mulEqM_2 {m : ℕ} (hm : m ≠ 0) :
    ArithmeticAbelianHeightsCondition_11 2 (m / primeFactorsFilter m) ∧ primeFactorsFilter m * (m / primeFactorsFilter m) = m := by
  classical
  set Q := ∏ p ∈ m.primeFactors with ¬ m.factorization p = 1, p ^ m.factorization p
  have hMLeIntermediateField : primeFactorsFilter m * Q = m := by
    calc primeFactorsFilter m * Q
        = (∏ p ∈ m.primeFactors with m.factorization p = 1, p ^ m.factorization p) * Q := by
          congr 1
          exact Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.1 hp).2, pow_one]
      _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
          Finset.prod_filter_mul_prod_filter_not _ _ _
      _ = m := (Nat.prod_primeFactors_pow_factorization hm).symm
  have he : 0 < primeFactorsFilter m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hMLeIntermediateField ▸ hm))
  have hdivImpl : m / primeFactorsFilter m = Q := Nat.div_eq_of_eq_mul_right he hMLeIntermediateField.symm
  rw [hdivImpl]
  refine ⟨⟨Finset.prod_pos fun p hp ↦
    pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hp).1) _, fun l hl logInProof_156 ↦ ?_⟩, hMLeIntermediateField⟩
  obtain ⟨p, hp, hlpImpl⟩ := (Nat.prime_iff.1 hl).dvd_finsetProd_iff _ |>.1 logInProof_156
  have hp' := Finset.mem_filter.1 hp
  have hpp := Nat.prime_of_mem_primeFactors hp'.1
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hl hpp).1 (hl.dvd_of_dvd_pow hlpImpl)
  have hpos := hpp.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hp'.1)
  exact (pow_dvd_pow l (by omega)).trans (Finset.dvd_prod_of_mem _ hp)

theorem naturalRadicalLePow_2 (hfull : NaturalRadicalCondition_2) {m : ℕ} (hm : m ≠ 0) :
    naturalRadical m ^ 2 * (m / primeFactorsFilter m) ≤ m ^ 2 := by
  obtain ⟨hQ, hMLeIntermediateField⟩ := mulEqM_2 hm
  set Q := m / primeFactorsFilter m
  have he : 0 < primeFactorsFilter m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hMLeIntermediateField ▸ hm))
  have hradImpl : naturalRadical m ≤ primeFactorsFilter m * naturalRadical Q :=
    calc naturalRadical m = naturalRadical (primeFactorsFilter m * Q) := by rw [hMLeIntermediateField]
      _ ≤ naturalRadical (primeFactorsFilter m) * naturalRadical Q := naturalRadicalPrimeFactorsPow.1 _ _
      _ ≤ primeFactorsFilter m * naturalRadical Q := Nat.mul_le_mul_right _ (naturalRadicalPrimeFactorsPow.2.2.1 _ he)
  calc naturalRadical m ^ 2 * Q ≤ (primeFactorsFilter m * naturalRadical Q) ^ 2 * Q := by gcongr
    _ = primeFactorsFilter m ^ 2 * (naturalRadical Q ^ 2 * Q) := by ring
    _ ≤ primeFactorsFilter m ^ 2 * (Q * Q) := by gcongr; exact hfull 2     Q hQ
    _ = (primeFactorsFilter m * Q) ^ 2 := by ring
    _ = m ^ 2 := by rw [hMLeIntermediateField]

theorem powLeMul_50 (k : ℕ) :
    4 * (k : ℝ) * (30 : ℝ) ^ (1 + 1 / 64 : ℝ) ≤ 3600 * k := by
  have h : (30 : ℝ) ^ (1 + 1 / 64 : ℝ) ≤ 30 ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 : (30 : ℝ) ^ (2 : ℝ) = 900 := by norm_num
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  nlinarith

end FibConditionCondition_2

open FibConditionCondition_2 in
theorem hfullFib : FibConditionCondition_2 := by
  intro hfull k hK n hn
  set δ : ℝ := 1 / 64 with hδ
  set A : ℝ := 4 * (k : ℝ) * 30 ^ (1 + δ)
  have hA0Impl : 0 ≤ A := by positivity
  have hA : A ≤ 3600 * k := powLeMul_50 k
  set m := Nat.fib n
  have hm0 : 0 < m := Nat.fib_pos.2 (by omega)
  obtain ⟨hQ, -⟩ := mulEqM_2 hm0.ne'
  set P := m / primeFactorsFilter m
  have hR : naturalRadical m ^ 2 * P ≤ m ^ 2 := naturalRadicalLePow_2 hfull hm0.ne'
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hP : (1 : ℝ) ≤ P := by exact_mod_cast hQ.1
  have hR' : ((naturalRadical m : ℕ) : ℝ) ^ 2 * P ≤ (m : ℝ) ^ 2 := by exact_mod_cast hR
  set r : ℝ := ((naturalRadical m : ℕ) : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hb : (m : ℝ) ^ 2 ≤ A * ((m : ℝ) * r) ^ (1 + δ) := by
    have := hK n hn
    rw [mul_assoc 30, Real.mul_rpow (by norm_num) (by positivity)] at this
    simpa only [A, mul_assoc] using this
  have hsq : (m : ℝ) ^ 4 ≤ A ^ 2 * (((m : ℝ) * r) ^ 2) ^ (1 + δ) := by
    rw [← Real.rpow_pow_comm (by positivity), ← mul_pow,
      show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) hb 2
  have hexpImpl : ((m : ℝ) ^ 4) ^ (1 + δ) = (m : ℝ) ^ (1 / 16 : ℝ) * (m : ℝ) ^ 4 := by
    rw [← Real.rpow_natCast (m : ℝ) 4, ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity)]
    congr 1
    push_cast
    rw [hδ]
    ring
  have key : (P : ℝ) ^ (1 + δ) * (m : ℝ) ^ 4 ≤ A ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) * (m : ℝ) ^ 4 :=
    calc (P : ℝ) ^ (1 + δ) * (m : ℝ) ^ 4
        ≤ (P : ℝ) ^ (1 + δ) * (A ^ 2 * (((m : ℝ) * r) ^ 2) ^ (1 + δ)) := by gcongr
      _ = A ^ 2 * (((m : ℝ) * r) ^ 2 * P) ^ (1 + δ) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
          ring
      _ ≤ A ^ 2 * ((m : ℝ) ^ 4) ^ (1 + δ) := by
          gcongr
          calc ((m : ℝ) * r) ^ 2 * P = (m : ℝ) ^ 2 * (r ^ 2 * P) := by ring
            _ ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ 2 := by gcongr
            _ = (m : ℝ) ^ 4 := by ring
      _ = A ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) * (m : ℝ) ^ 4 := by rw [hexpImpl]; ring
  have hEvalGtElim := le_of_mul_le_mul_right key (by positivity)
  calc ((m / primeFactorsFilter m : ℕ) : ℝ) = (P : ℝ) := rfl
    _ ≤ (P : ℝ) ^ (1 + δ) := Real.self_le_rpow_of_one_le hP (by norm_num)
    _ ≤ A ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) := hEvalGtElim
    _ ≤ (3600 * (k : ℝ)) ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) := by gcongr
    _ = ((arithmeticExplicitInequalities_28 k : ℕ) : ℝ) * (Nat.fib n : ℝ) ^ (1 / 16 : ℝ) := by
          simp only [arithmeticExplicitInequalities_28, m]
          push_cast
          ring

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
