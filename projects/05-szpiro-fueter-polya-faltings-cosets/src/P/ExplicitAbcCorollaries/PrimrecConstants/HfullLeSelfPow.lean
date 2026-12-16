module

public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimeConditionCondition

public section

namespace Corollaries

open AbcStatement

private theorem mulEqM_2 {m : ℕ} (hm : m ≠ 0) :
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

private theorem naturalRadicalLePow_2 (hframesInProof : NaturalRadicalCondition) (hfull : NaturalRadicalCondition_2)
    {m : ℕ} (hm : m ≠ 0) : naturalRadical m ^ 2 * (m / primeFactorsFilter m) ≤ m ^ 2 := by
  obtain ⟨hQ, hMLeIntermediateField⟩ := mulEqM_2 hm
  set Q := m / primeFactorsFilter m
  have he : 0 < primeFactorsFilter m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hMLeIntermediateField ▸ hm))
  have hradImpl : naturalRadical m ≤ primeFactorsFilter m * naturalRadical Q :=
    calc naturalRadical m = naturalRadical (primeFactorsFilter m * Q) := by rw [hMLeIntermediateField]
      _ ≤ naturalRadical (primeFactorsFilter m) * naturalRadical Q := hframesInProof.1 _ _
      _ ≤ primeFactorsFilter m * naturalRadical Q := Nat.mul_le_mul_right _ (hframesInProof.2.2.1 _ he)
  calc naturalRadical m ^ 2 * Q ≤ (primeFactorsFilter m * naturalRadical Q) ^ 2 * Q := by gcongr
    _ = primeFactorsFilter m ^ 2 * (naturalRadical Q ^ 2 * Q) := by ring
    _ ≤ primeFactorsFilter m ^ 2 * (Q * Q) := by gcongr; exact hfull 2     Q hQ
    _ = (primeFactorsFilter m * Q) ^ 2 := by ring
    _ = m ^ 2 := by rw [hMLeIntermediateField]

theorem hfullLeSelfPow : NaturalInequalityAtCondition_24 := by
  intro hframesInProof hfull ε K hε hK habc a n ha hn
  set m := a ^ n - 1
  have hpowImpl : 2 ≤ a ^ n := ha.trans (Nat.le_self_pow (by omega) a)
  have hm0 : 0 < m := by omega
  obtain ⟨hQ, -⟩ := mulEqM_2 hm0.ne'
  set P := m / primeFactorsFilter m
  have hR : naturalRadical (m * a ^ n) ^ 2 * P ≤ a ^ (2 * n + 2) := by
    have hra : naturalRadical (m * a ^ n) ≤ naturalRadical m * a := (hframesInProof.1 _ _).trans <|
      Nat.mul_le_mul_left _ ((hframesInProof.2.1 a n (by omega)).le.trans (hframesInProof.2.2.1 a (by omega)))
    calc naturalRadical (m * a ^ n) ^ 2 * P ≤ (naturalRadical m * a) ^ 2 * P := by gcongr
      _ = naturalRadical m ^ 2 * P * a ^ 2 := by ring
      _ ≤ m ^ 2 * a ^ 2 := by gcongr; exact naturalRadicalLePow_2                   hframesInProof hfull hm0.ne'
      _ ≤ (a ^ n) ^ 2 * a ^ 2 := by gcongr; omega
      _ = a ^ (2 * n + 2) := by ring
  have hPowNeZeroIdentity := habc 1 m (a ^ n) one_pos hm0 (Nat.coprime_one_left m) (by omega)
  rw [one_mul] at hPowNeZeroIdentity
  push_cast at hPowNeZeroIdentity
  have hA : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hA0Impl : (0 : ℝ) < a := by linarith
  have hP : (1 : ℝ) ≤ P := by exact_mod_cast hQ.1
  have hR' : ((naturalRadical (m * a ^ n) : ℕ) : ℝ) ^ 2 * P ≤ (a : ℝ) ^ (2 * n + 2) := by exact_mod_cast hR
  rcases le_or_gt ε 1 with hSubMemPow | hSubMemPow
  · have hsq : (a : ℝ) ^ (2 * n) ≤ K ^ 2 * (((naturalRadical (m * a ^ n) : ℕ) : ℝ) ^ 2) ^ (1 + ε) := by
      rw [← Real.rpow_pow_comm (Nat.cast_nonneg _), pow_mul', ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hPowNeZeroIdentity 2
    have hexpImpl : ((a : ℝ) ^ (2 * n + 2)) ^ (1 + ε) =
        (a : ℝ) ^ (2 * (1 + ε)) * (a : ℝ) ^ (2 * ε * n) * (a : ℝ) ^ (2 * n) := by
      rw [← Real.rpow_natCast (a : ℝ) (2 * n + 2), ← Real.rpow_natCast (a : ℝ) (2 * n),
        ← Real.rpow_mul hA0Impl.le, ← Real.rpow_add hA0Impl, ← Real.rpow_add hA0Impl]
      congr 1
      push_cast
      ring
    have key : (P : ℝ) ^ (1 + ε) * (a : ℝ) ^ (2 * n) ≤
        K ^ 2 * (a : ℝ) ^ (2 * (1 + ε)) * (a : ℝ) ^ (2 * ε * n) * (a : ℝ) ^ (2 * n) :=
      calc (P : ℝ) ^ (1 + ε) * (a : ℝ) ^ (2 * n)
          ≤ (P : ℝ) ^ (1 + ε) * (K ^ 2 * (((naturalRadical (m * a ^ n) : ℕ) : ℝ) ^ 2) ^ (1 + ε)) := by
            gcongr
        _ = K ^ 2 * (((naturalRadical (m * a ^ n) : ℕ) : ℝ) ^ 2 * P) ^ (1 + ε) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
            ring
        _ ≤ K ^ 2 * ((a : ℝ) ^ (2 * n + 2)) ^ (1 + ε) := by gcongr
        _ = _ := by rw [hexpImpl]; ring
    have hEvalGtElim := le_of_mul_le_mul_right key (by positivity)
    have h4 : (a : ℝ) ^ (2 * (1 + ε)) ≤ (a : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    calc (P : ℝ) ≤ (P : ℝ) ^ (1 + ε) := Real.self_le_rpow_of_one_le hP (by linarith)
      _ ≤ K ^ 2 * (a : ℝ) ^ (2 * (1 + ε)) * (a : ℝ) ^ (2 * ε * n) := hEvalGtElim
      _ ≤ K ^ 2 * (a : ℝ) ^ 4 * (a : ℝ) ^ (2 * ε * n) := by gcongr
      _ = (K * (a : ℝ) ^ 2) ^ 2 * (a : ℝ) ^ (2 * ε * n) := by ring
  · have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (P : ℝ) ≤ (a : ℝ) ^ n := by exact_mod_cast (Nat.div_le_self _ _).trans (by omega)
      _ = (a : ℝ) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (a : ℝ) ^ (2 * ε * n) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
      _ ≤ (K * (a : ℝ) ^ 2) ^ 2 * (a : ℝ) ^ (2 * ε * n) := by
          refine le_mul_of_one_le_left (by positivity) (one_le_pow₀ ?_)
          exact one_le_mul_of_one_le_of_one_le hK (by nlinarith)

end Corollaries
