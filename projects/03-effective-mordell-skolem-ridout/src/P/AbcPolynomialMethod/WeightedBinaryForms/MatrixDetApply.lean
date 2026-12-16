module
public import P.AbcPolynomialMethod.WeightedBinaryForms.PrimeCoprimeCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator

theorem succIterateSuccApply_3 (isWeightedHomogeneous_35 : PrimeNatDegreeCondition) {p : ℕ} [Fact p.Prime] {a b E : ℕ} {Q : submoduleBinaryPolynomial p}
    (hQ : CoeffIsWeightedHomogeneousCondition p a b E Q) (k : ℕ) : CoeffIsWeightedHomogeneousCondition p a b (E - k * a) ((sumPolynomialInProof p b)^[k] Q) := by
  induction k with
  | zero => simpa using hQ
  | succ k ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul, ← Nat.sub_sub]
    exact (isWeightedHomogeneous_35 p a b (E - k * a) _ 0).1 ih

theorem matrixDetApply_4 (isWeightedHomogeneous_35 : PrimeNatDegreeCondition) : PrimePderivDivisibilityCondition := by
  intro p _ a b E T Q hQ
  classical
  obtain ⟨w, hw⟩ : ∃ w : ℕ,
      w = (∑ k : Fin (T + 1), (E - (k : ℕ) * a)) - ∑ i : Fin (T + 1), p * (a + b) * (i : ℕ) := ⟨_, rfl⟩
  refine ⟨w, ?_, ?_⟩
  · rw [Matrix.det_apply']
    refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
    by_cases hP : ∏ i, pderivDivisibility p b T Q (σ i) i = 0
    · rw [hP, mul_zero]
      exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
    have hNeInProof : ∀ i, pderivDivisibility p b T Q (σ i) i ≠ 0 := fun i => Finset.prod_ne_zero_iff.1 hP i (Finset.mem_univ i)
    have hle : ∀ i : Fin (T + 1), p * (a + b) * (i : ℕ) ≤ E - (σ i : ℕ) * a := fun i =>
      not_lt.1 fun hlt => hNeInProof i ((succIterateSuccApply_3 isWeightedHomogeneous_35 hQ (σ i) i).2 hlt)
    have hprodImpl := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ (fun i => pderivDivisibility p b T Q (σ i) i)
      (fun i => (E - (σ i : ℕ) * a) - p * (a + b) * (i : ℕ)) fun i _ => (succIterateSuccApply_3 isWeightedHomogeneous_35 hQ (σ i) i).1
    have hsum : (∑ i, ((E - (σ i : ℕ) * a) - p * (a + b) * (i : ℕ))) = w := by
      rw [Finset.sum_tsub_distrib _ (fun i _ => hle i),
        Equiv.sum_comp σ (fun k : Fin (T + 1) => E - (k : ℕ) * a), hw]
    rw [hsum] at hprodImpl
    have hC := (MvPolynomial.isWeightedHomogeneous_C (Arithmetic.Roth.wt a b)
      (((Equiv.Perm.sign σ : ℤ) : intermediateFieldAlgebraicClosure p))).mul hprodImpl
    rw [zero_add, map_intCast] at hC
    exact hC
  · rw [hw, ← Fin.sum_univ_eq_sum_range (fun j => E - p * (a + b) * j)]
    calc _ ≤ (∑ _k : Fin (T + 1), E) - ∑ i : Fin (T + 1), p * (a + b) * (i : ℕ) :=
          Nat.sub_le_sub_right (Finset.sum_le_sum fun k _ => Nat.sub_le _ _) _
      _ ≤ ∑ j : Fin (T + 1), (E - p * (a + b) * (j : ℕ)) := by
        rw [tsub_le_iff_right, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => le_tsub_add

end Arithmetic.Roth.WittDerivationOperator
