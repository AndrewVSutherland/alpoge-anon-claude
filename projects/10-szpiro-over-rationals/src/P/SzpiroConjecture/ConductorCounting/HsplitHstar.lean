module
public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition2

public section

namespace Corollaries.ConductorCount

private lemma addIdentity_714 (m : ℕ) (φ ψ : ℤ → ℤ → ℝ) :
    rangeInProof_10 m (fun A B => φ A B + ψ A B) = rangeInProof_10 m φ + rangeInProof_10 m ψ := by
  simp only [rangeInProof_10, Finset.sum_add_distrib, add_div]

private lemma subIdentity_281 (m : ℕ) (φ ψ : ℤ → ℤ → ℝ) :
    rangeInProof_10 m (fun A B => φ A B - ψ A B) = rangeInProof_10 m φ - rangeInProof_10 m ψ := by
  simp only [rangeInProof_10, Finset.sum_sub_distrib, sub_div]

private lemma sumNegDistribNegDivGt (m : ℕ) (φ : ℤ → ℤ → ℝ) :
    rangeInProof_10 m (fun A B => -φ A B) = -rangeInProof_10 m φ := by
  simp only [rangeInProof_10, Finset.sum_neg_distrib, neg_div]

private lemma mulIdentity_1021 (m : ℕ) (φ : ℤ → ℤ → ℝ) (c : ℝ) :
    rangeInProof_10 m (fun A B => φ A B * c) = rangeInProof_10 m φ * c := by
  simp only [rangeInProof_10, ← Finset.sum_mul, div_mul_eq_mul_div]

private lemma rangeEqZero_29 (m : ℕ) : rangeInProof_10 m (fun _ _ => 0) = 0 := by
  simp [rangeInProof_10]

private lemma powIdentity_624 {p : ℕ} (hp : p.Prime) (e : ℕ) (A B : ℤ) :
    factorizationProd (p ^ e) A B = corollariesInProof_19 p e A B := by
  rw [factorizationProd, hp.factorization_pow, Finsupp.prod_single_index (by simp [corollariesInProof_19])]

private lemma powIdentity_1091 (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ)
    (A B : ℤ) : factorizationProd_2 f (p ^ e) A B = corollariesConductorCount_2 f p e A B := by
  rw [factorizationProd_2, hp.factorization_pow, Finsupp.prod_single_index (by simp [corollariesConductorCount_2])]

private lemma addEqPow_67 (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hPBound : 5 ≤ p) (k : ℕ) (A B : ℤ) :
    corollariesConductorCount_2 f p (k + 2) A B = (p : ℝ) ^ k := by
  simp [corollariesConductorCount_2, show ¬ p < 5 by omega]

private lemma powIdentity_521 (prodMulDistribHprod : RangeCondition_6) (hstar : PrimeCondition_24) {p : ℕ}
    (hp : p.Prime) (hPBound : 5 ≤ p) (k : ℕ) :
    rangeInProof_10 (p ^ ((k + 2) * 6)) (fun A B => corollariesConductorCount_7 p A B k) =
      if k = 1 ∨ k = 2 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 2)
      else if k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 1)
      else 0 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases (show k ≤ 8 ∨ 9 ≤ k by omega) with hk | hk
  · interval_cases k <;>
      simp (disch := omega) [corollariesConductorCount_7, subIdentity_281, rangeEqZero_29,
        prodMulDistribHprod p hp.one_lt.le, hstar p hp hPBound]
    all_goals field_simp
    all_goals ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 9 := ⟨k - 9, by omega⟩
    split_ifs with h₁ h₂
    · omega
    · omega
    · exact rangeEqZero_29 _

private lemma powIdentity_499 (hsplit : PrimeCondition_27) (primeCondition_26 : PrimeCondition_23)
    (prodMulDistribHprod : RangeCondition_6) (hstar : PrimeCondition_24) {p : ℕ} (hp : p.Prime) (hPBound : 5 ≤ p) (k : ℕ) :
    rangeInProof_10 (p ^ ((k + 2) * 6)) (fun A B => (corollariesInProof_19 p (k + 2) A B : ℝ)) =
      corollariesConductorCount_6 p k := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [(hsplit p hp hPBound _ _).2.1, rangeInProof_10, corollariesConductorCount_6]
  have hLtInProof_10 : (fun A B => (corollariesInProof_19 p (k + 2) A B : ℝ)) = fun A B =>
      corollariesConductorCount (CorollariesCondition_26 p (k + 1) A B) - corollariesConductorCount (CorollariesCondition_26 p (k + 2) A B) +
      ((if 5 ≤ k then
        corollariesConductorCount (CorollariesCondition_35 p (k - 4) A B) - corollariesConductorCount (CorollariesCondition_35 p (k - 3) A B)
      else 0) + corollariesConductorCount_7 p A B k) := by
    funext A B
    rw [(hsplit p hp hPBound A B).2.2 k hk, add_assoc]
  rw [hLtInProof_10, addIdentity_714, subIdentity_281, addIdentity_714,
    powIdentity_521 prodMulDistribHprod hstar hp hPBound,
    primeCondition_26 p hp hPBound _ _ (by omega) (by omega), primeCondition_26 p hp hPBound _ _ (by omega) (by omega)]
  rcases lt_or_ge k 5 with h5 | h5
  · simp only [not_le.mpr h5, hk.ne', ↓reduceIte, rangeEqZero_29, corollariesConductorCount_6]
    field_simp
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
    rw [show j + 5 - 4 = j + 1 by omega, show j + 5 - 3 = j + 2 by omega]
    simp only [h5, hk.ne', ↓reduceIte, subIdentity_281, corollariesConductorCount_6,
      hstar p hp hPBound (j + 1) ((j + 5 + 2) * 6) (by omega) (by omega),
      hstar p hp hPBound (j + 2) ((j + 5 + 2) * 6) (by omega) (by omega)]
    field_simp
    ring

theorem hsplitHstar : PrimeConditionCondition_30 := by
  intro hsplit primeCondition_26 prodMulDistribHprod hstar f p hp hPBound
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨?_, fun k => ?_⟩
  · have hcoeff : rangeFactorizationProd f p = rangeFactorizationProd f (p ^ 1) := by rw [pow_one]
    have hLtInProof_10 : (fun A B => (corollariesInProof_19 p 1 A B : ℝ)) = fun A B =>
        -(corollariesConductorCount (CorollariesCondition_26 p 2 A B) + corollariesConductorCount (CorollariesConductorCountCondition_2   p 1 2 A B)) :=
      funext₂ fun A B => (hsplit p hp hPBound A B).1
    rw [hcoeff, rangeFactorizationProd]
    simp only [powIdentity_624 hp, powIdentity_1091 f hp]
    simp only [corollariesConductorCount_2, Nat.one_lt_two, ↓reduceIte, Real.one_rpow, mul_one, ← pow_mul, hLtInProof_10,
      sumNegDistribNegDivGt, addIdentity_714, primeCondition_26 p hp hPBound 2 (1 *      6) (by omega) (by omega),
      prodMulDistribHprod p hp.one_lt.le 1 2 (1 * 6) (by omega) (by omega)]
    field_simp
    ring
  · simp only [rangeFactorizationProd, powIdentity_624 hp, powIdentity_1091 f hp,
      addEqPow_67 f hPBound, mulIdentity_1021, ← pow_mul,
      powIdentity_499 hsplit primeCondition_26 prodMulDistribHprod hstar hp hPBound]

end Corollaries.ConductorCount
