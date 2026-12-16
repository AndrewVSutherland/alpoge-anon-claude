module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.MinConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open MvPolynomial

private theorem coeffIdentity_354 {Φ : MvPolynomial (Fin 2) ℤ} {s : Finset (Fin 2 →₀ ℕ)}
    (h : Φ.support ⊆ s) : IsOpenIsConnectedCondition Φ = ∑ m ∈ s, |(Φ.coeff m : ℝ)| := by
  unfold IsOpenIsConnectedCondition
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff] at hm
  simp [hm]

private theorem addBound_577 (p q : MvPolynomial (Fin 2) ℤ) : IsOpenIsConnectedCondition (p + q) ≤ IsOpenIsConnectedCondition p + IsOpenIsConnectedCondition q := by
  classical
  rw [coeffIdentity_354 (MvPolynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    coeffIdentity_354 (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    coeffIdentity_354 (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add, Int.cast_add]
  exact abs_add_le _ _

private theorem monomialLeOne_4 (s : Fin 2 →₀ ℕ) : IsOpenIsConnectedCondition (monomial s (1 : ℤ)) ≤ 1 := by
  rw [coeffIdentity_354 MvPolynomial.support_monomial_subset]
  simp

theorem mvPolynomialBound_38 : IsOpenIsConnectedCondition (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ) ≤ 2 := by
  have hm : ∀ i j k : Fin 2, (X i * X j * X k : MvPolynomial (Fin 2) ℤ) =
      monomial (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) 1 := by
    intro i j k
    simp only [X, monomial_mul, mul_one]
  rw [mul_add, hm, hm]
  refine (addBound_577 _ _).trans ?_
  linarith [monomialLeOne_4 (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 0 1),
    monomialLeOne_4 (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 1 1)]

theorem subEqLog_2 (n : ℕ) :
    heightOneSpectrumValuation (2 - 1) (n : ℤ) = Real.log ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) := by
  unfold heightOneSpectrumValuation
  rw [Int.natAbs_cast, Nat.cast_prod, Real.log_prod (fun l hl => by
    exact_mod_cast (Nat.mem_primeFactors.mp hl).1.ne_zero)]
  refine Finset.sum_congr rfl fun l hl => ?_
  obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.mp hl
  have hpos : 0 < n.factorization l := hp.factorization_pos_of_dvd hn hd
  rw [show min (2 - 1) (n.factorization l) = 1 by omega]
  simp

theorem hcposInProof (hX : IsHomogeneousSquarefreeCondition 3 (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ)) : SqrtConditionCondition_2 := by
  intro C hC t a b c ha hb hab hc hFieldTermLeMul
  have submoduleMatrix_215 : (c : ℤ) = a + b := by exact_mod_cast hc.symm
  have hcR : (c : ℝ) = a + b := by exact_mod_cast hc.symm
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have finiteIndexInProof_16 : (0 : ℝ) < b := by exact_mod_cast hb
  have hcpos : (0 : ℝ) < c := by rw [hcR]; linarith
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hcop : IsCoprime (a : ℤ) (-(c : ℤ)) := by
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hab
    exact ⟨u - v, -v, by rw [submoduleMatrix_215]; linear_combination huv⟩
  have logHeightLeFinrank : optionEquivLeftEqAeval_2 (X 0 * X 1 * (X 0 + X 1)) (a : ℤ) (-(c : ℤ)) = ((a * b * c : ℕ) : ℤ) := by
    simp [optionEquivLeftEqAeval_2, submoduleMatrix_215]
    try ring
  have hNeInProof : optionEquivLeftEqAeval_2 (X 0 * X 1 * (X 0 + X 1)) (a : ℤ) (-(c : ℤ)) ≠ 0 := by
    rw [logHeightLeFinrank]; exact_mod_cast (Nat.mul_pos (Nat.mul_pos ha hb) (by omega)).ne'
  have hmax : maxInProof_14 (a : ℤ) (-(c : ℤ)) = c := by
    unfold maxInProof_14
    push_cast
    rw [abs_neg, abs_of_nonneg haR.le, abs_of_nonneg hcpos.le]
    exact max_eq_right (by rw [hcR]; linarith)
  have hLc : Real.log (IsOpenIsConnectedCondition (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ)) ≤ 1 := by
    have h0 : 0 ≤ IsOpenIsConnectedCondition (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ) :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    rcases h0.eq_or_lt with h | h
    · rw [← h, Real.log_zero]; norm_num
    · linarith [Real.log_le_sub_one_of_pos h, mvPolynomialBound_38]
  have hC0Impl : (0 : ℝ) ≤ (C 2 3 (40 * t + 39) : ℝ) := Nat.cast_nonneg _
  have hLogBound_75 : (C 2 3 (40 * t + 39) : ℝ) * (1 + Real.log (IsOpenIsConnectedCondition (X 0 * X 1 * (X 0 + X 1)))) ≤
      Real.log (maxInProof_14 (a : ℤ) (-(c : ℤ))) := by
    rw [hmax]
    have h2 : ((arithmeticRoth_52 C t : ℕ) : ℝ) = 2 * (C 2 3 (40 * t + 39) : ℝ) + 8 * t + 10 := by
      simp [arithmeticRoth_52]
    have ht0Impl : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (show 1 + Real.log (IsOpenIsConnectedCondition (X 0 * X 1 * (X 0 + X 1) :
      MvPolynomial (Fin 2) ℤ)) ≤ 2 by linarith) hC0Impl]
  have hk : SqrtCondition 2 3 (Real.sqrt 6) := Or.inr ⟨rfl, by norm_num⟩
  have main := hC 2 3 (40 * t + 39) le_rfl le_rfl (Real.sqrt 6) hk _ hX (a : ℤ) (-(c : ℤ)) hcop hNeInProof hLogBound_75
  rw [hmax, logHeightLeFinrank, subEqLog_2] at main
  have hβ : (1 : ℝ) / (((40 * t + 39 : ℕ) : ℝ) + 1) = 1 / ((t : ℝ) + 1) / 40 := by
    push_cast
    rw [div_div]
    congr 1
    ring
  rw [hβ] at main
  have hradImpl : (0 : ℝ) < ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
      (Nat.mem_primeFactors.mp hp).1.ne_zero)
  rw [← Real.log_lt_log_iff hcpos (Real.rpow_pos_of_pos hradImpl _), Real.log_rpow hradImpl]
  have hL0Impl : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg hc1
  set L := Real.log (c : ℝ)
  set R := Real.log ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ)
  set e := 1 / ((t : ℝ) + 1) with he
  set s := Real.sqrt 6 with hs
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := by
    rw [he, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    linarith
  have hSumUnivSixIdentity : s ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hMain : 2.44 < s := by nlinarith
  have hShapeEqInfinitePlace : s < 2.45 := by nlinarith
  have main' : (3 - s - 2 * (e / 40)) * L < R := by
    have := main
    push_cast at this
    linarith
  have hθ : 0 < 3 - s := by linarith
  have hinImpl : 0 ≤ (3 - s) ^ 2 - 1 / 20 - e * (3 - s) / 20 := by
    nlinarith [mul_le_of_le_one_left hθ.le he1]
  have hMatrixBound : 0 ≤ e * (3 - s) ^ 2 - 2 * (e / 40) - 2 * (e / 40) * e * (3 - s) := by
    have : e * (3 - s) ^ 2 - 2 * (e / 40) - 2 * (e / 40) * e * (3 - s) =
        e * ((3 - s) ^ 2 - 1 / 20 - e * (3 - s) / 20) := by ring
    rw [this]
    exact mul_nonneg he0.le hinImpl
  have lamInProof_79 : 0 < 1 + e * (3 - s) := by positivity
  have key : (3 - s) * L < (1 + e * (3 - s)) * R := by
    nlinarith [mul_lt_mul_of_pos_left main' lamInProof_79, mul_nonneg hMatrixBound hL0Impl]
  rw [div_add' _ _ _ hθ.ne', div_mul_eq_mul_div, lt_div_iff₀ hθ]
  linarith

end Arithmetic.Roth
