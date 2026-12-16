module
public import P.BombieriLangHeights.AmpleCotangent.LogCondition

public section

noncomputable section

namespace Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3

open MvPolynomial

variable {K σ : Type} [Field K] (v : AbsoluteValue K ℝ)

private theorem coeffIdentity_217 (p : MvPolynomial σ K) {S : Finset (σ →₀ ℕ)} (h : p.support ⊆ S) :
    l1InProof v p = ∑ μ ∈ S, v (p.coeff μ) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ, map_zero]

private theorem valueNonneg_306 (p : MvPolynomial σ K) : 0 ≤ l1InProof v p :=
  Finset.sum_nonneg fun _ _ => v.nonneg _

private theorem valueNonneg_389 (p : MvPolynomial σ K) : 0 ≤ supportCoeff_5 v p :=
  Real.iSup_nonneg fun _ => v.nonneg _

private theorem coeffBound_40 (p : MvPolynomial σ K) (μ : σ →₀ ℕ) : v (p.coeff μ) ≤ supportCoeff_5 v p := by
  by_cases hμ : μ ∈ p.support
  · exact le_ciSup (f := fun ν : p.support => v (p.coeff ν)) (Set.finite_range _).bddAbove ⟨μ, hμ⟩
  · rw [notMem_support_iff.mp hμ, map_zero]
    exact valueNonneg_389 v p

private theorem cBound_37 (p : MvPolynomial σ K) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ μ, v (p.coeff μ) ≤ c) : supportCoeff_5 v p ≤ c :=
  Real.iSup_le (fun μ => h μ) hc

private theorem monomialEqNatAbs (μ : σ →₀ ℕ) (c : K) : l1InProof v (monomial μ c) = v c := by
  classical
  rw [coeffIdentity_217 v _ (support_monomial_subset (s := μ) (a := c)), Finset.sum_singleton,
    coeff_monomial, ite_eq_left_iff.mpr fun h => (h rfl).elim]

private theorem supportBound (p p' : MvPolynomial σ K) :
    l1InProof v (p + p') ≤ l1InProof v p + l1InProof v p' := by
  classical
  rw [coeffIdentity_217 v _ support_add, coeffIdentity_217 v p Finset.subset_union_left,
    coeffIdentity_217 v p' Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ => by simpa using v.add_le (p.coeff μ) (p'.coeff μ)

private theorem mulBoundInProof_41 (p p' : MvPolynomial σ K) :
    l1InProof v (p * p') ≤ l1InProof v p * l1InProof v p' := by
  classical
  have hprodImpl : p * p' = ∑ α ∈ p.support, ∑ β ∈ p'.support, monomial (α + β) (p.coeff α * p'.coeff β) := by
    conv_lhs => rw [p.as_sum, p'.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have hzeroImpl : l1InProof v (0 : MvPolynomial σ K) = 0 := by simp [l1InProof]
  calc l1InProof v (p * p')
      ≤ ∑ α ∈ p.support, l1InProof v (∑ β ∈ p'.support, monomial (α + β) (p.coeff α * p'.coeff β)) := by
        rw [hprodImpl]; exact Finset.le_sum_of_subadditive _ hzeroImpl.le (supportBound v) _ _
    _ ≤ ∑ α ∈ p.support, ∑ β ∈ p'.support, v (p.coeff α) * v (p'.coeff β) := by
        refine Finset.sum_le_sum fun α _ => ?_
        refine (Finset.le_sum_of_subadditive _ hzeroImpl.le (supportBound v) _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun β _ => by rw [monomialEqNatAbs, map_mul]
    _ = l1InProof v p * l1InProof v p' := by rw [l1InProof, l1InProof, Finset.sum_mul_sum]

private theorem mulBoundInProof_323 (hvImpl : IsNonarchimedean v) (p p' : MvPolynomial σ K) :
    supportCoeff_5 v (p * p') ≤ supportCoeff_5 v p * supportCoeff_5 v p' := by
  classical
  have hc := mul_nonneg (valueNonneg_389 v p) (valueNonneg_389 v p')
  refine cBound_37 v _ hc fun μ => ?_
  rw [coeff_mul]
  refine Finset.sum_induction _ (fun x => v x ≤ supportCoeff_5 v p * supportCoeff_5 v p') ?_ ?_ ?_
  · exact fun a b ha hb => (hvImpl a b).trans (max_le ha hb)
  · rw [map_zero]; exact hc
  · intro x _
    rw [map_mul]
    exact mul_le_mul (coeffBound_40 v p _) (coeffBound_40 v p' _) (v.nonneg _) (valueNonneg_389 v p)

private theorem mvPolynomialEqOne_8 : l1InProof v (1 : MvPolynomial σ K) = 1 := by
  rw [← C_1, C_apply, monomialEqNatAbs, map_one]

private theorem mvPolynomialLeOne_58 : supportCoeff_5 v (1 : MvPolynomial σ K) ≤ 1 := by
  classical
  refine cBound_37 v _ zero_le_one fun μ => ?_
  rw [coeff_one]
  split_ifs <;> simp

theorem inductionOnEmpty_3 : AbsoluteValueMvPolynomialCondition_4 := by
  intro K _ v σ α s f
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [mvPolynomialEqOne_8], fun _ => by simpa using mvPolynomialLeOne_58 v⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    refine ⟨(mulBoundInProof_41 v _ _).trans (mul_le_mul_of_nonneg_left ih.1 (valueNonneg_306 v _)), fun hvImpl => ?_⟩
    exact (mulBoundInProof_323 v hvImpl _ _).trans (mul_le_mul_of_nonneg_left (ih.2 hvImpl) (valueNonneg_389 v _))

end Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3
