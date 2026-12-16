module
public import P.AbcPolynomialMethod.WeightedBinaryForms.PrimeCoprimeCondition

@[expose] public section

namespace Arithmetic.Roth.WittDerivationOperator

theorem rangeEqAdd_22 (c E T : ℕ) (h : c * T ≤ E) :
    2 * ((∑ j ∈ Finset.range (T + 1), (E - c * j) : ℕ) : ℤ) = (T + 1) * (2 * E - c * T) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h' : c * T ≤ E := le_trans (Nat.mul_le_mul_left c (Nat.le_succ T)) h
    rw [Finset.sum_range_succ, Nat.cast_add, mul_add, ih h', Nat.cast_sub h]
    push_cast
    ring

theorem rangeInProof_63 (divTwoMulTwoOfEven : PrimeNatDegreeCondition_4) (divTwoMulTwoOfEven_4 : PrimeNatDegreeCondition_3) (divTwoMulTwoOfEven_2 : PrimePderivDivisibilityCondition) (divTwoMulTwoOfEven_3 : PrimeIsWeightedHomogeneousCondition) : PrimeNatDegreeCondition_5 := by
  intro p _ a b E T r h om δ i Q ha hb hbpImpl hQ hdegImpl hPowEqPolynomial hiso hs pairInProof_27
  have hD := divTwoMulTwoOfEven p b T Q hb hbpImpl hQ hdegImpl hPowEqPolynomial
  obtain ⟨w, hDivTwoMulTwoOfEven, hValuationEqBy_2⟩ := divTwoMulTwoOfEven_2 p a b E T Q hiso
  let S : Fin r → ℕ := fun s => ∑ j ∈ Finset.range (T + 1), (i s - p * j)
  let m : Fin r → ℕ := fun s => S s - T * (T + 1) / 2
  have hdvd : ∀ s, h s ^ m s ∣ (pderivDivisibility p b T Q).det := by
    intro s
    by_cases hc : T * (T + 1) / 2 ≤ S s
    · exact divTwoMulTwoOfEven_4 p a b T (i s) (m s) (h s) (om s) Q (hs s).2.1 hdegImpl.le (hs s).2.2 (Nat.sub_add_cancel hc).le
    · have h0 : m s = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hc)
      rw [h0, pow_zero]
      exact one_dvd _
  have hwt := divTwoMulTwoOfEven_3 p a b w r (pderivDivisibility p b T Q).det h δ m ha hb hD hDivTwoMulTwoOfEven (fun s => ⟨(hs s).1, hdvd s⟩) pairInProof_27
  have hE : p * (a + b) * T ≤ E := by
    by_contra hlt
    have h0 := (hiso T).2 (not_le.mp hlt)
    rw [← hdegImpl] at h0
    exact hQ (Polynomial.leadingCoeff_eq_zero.mp h0)
  have hper : ∀ s, (δ s : ℤ) * (2 * ∑ j ∈ Finset.range (T + 1), ((i s - p * j : ℕ) : ℤ) - T * (T + 1)) ≤
      2 * ((δ s * m s : ℕ) : ℤ) := by
    intro s
    have logHeightLeFinrank : T * (T + 1) / 2 * 2 = T * (T + 1) := Nat.div_two_mul_two_of_even (Nat.even_mul_succ_self T)
    have h1 : 2 * S s ≤ 2 * m s + T * (T + 1) := by
      show 2 * S s ≤ 2 * (S s - T * (T + 1) / 2) + T * (T + 1)
      generalize T * (T + 1) = K at logHeightLeFinrank ⊢
      omega
    have h2 : 2 * (S s : ℤ) ≤ 2 * (m s : ℤ) + T * (T + 1) := by exact_mod_cast h1
    have hS : ∑ j ∈ Finset.range (T + 1), ((i s - p * j : ℕ) : ℤ) = ((S s : ℕ) : ℤ) := (Nat.cast_sum _ _).symm
    rw [hS]
    push_cast
    have hδ : (0 : ℤ) ≤ δ s := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (show 2 * (S s : ℤ) - T * (T + 1) ≤ 2 * (m s : ℤ) by linarith) hδ]
  calc ∑ s, (δ s : ℤ) * (2 * ∑ j ∈ Finset.range (T + 1), ((i s - p * j : ℕ) : ℤ) - T * (T + 1))
      ≤ ∑ s, 2 * ((δ s * m s : ℕ) : ℤ) := Finset.sum_le_sum fun s _ => hper s
    _ = 2 * ((∑ s, δ s * m s : ℕ) : ℤ) := by rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ 2 * (w : ℤ) := by exact_mod_cast Nat.mul_le_mul_left 2 hwt
    _ ≤ 2 * ((∑ j ∈ Finset.range (T + 1), (E - p * (a + b) * j) : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 hValuationEqBy_2
    _ = (T + 1) * (2 * E - p * (a + b) * T) := by
      rw [rangeEqAdd_22 _ _ _ hE]
      push_cast
      ring

end Arithmetic.Roth.WittDerivationOperator
