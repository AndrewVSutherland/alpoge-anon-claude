import P.EffectiveVojtaInequality.TangentFormHeights.DualConditionOrderOneCenters

noncomputable section
namespace Arithmetic.TangentFormHeights.PrimeCharPCondition
open MvPolynomial

variable {ι τ F : Type} [Field F]

private theorem supportIdentity_60 (ρ : ι → MvPolynomial τ F) (i : ι) :
    existsMvPolynomialAeval_3 ρ i = ∑ α : (ρ i).support,
      X (.inl ⟨i, α⟩) * rename Sum.inr (monomial α.1 (1 : ℤ)) := by
  simp only [existsMvPolynomialAeval_3, rename_monomial]

private theorem elimEqCoeff_3 (ρ : ι → MvPolynomial τ F) (z : τ → F) (i : ι) (α : (ρ i).support) :
    Sum.elim (supportInProof ρ) z (.inl ⟨i, α⟩) = (ρ i).coeff α :=
  rfl

private theorem aevalIdentity_188 (ρ : ι → MvPolynomial τ F) (z : τ → F) (i : ι) :
    aeval (Sum.elim (supportInProof ρ) z) (existsMvPolynomialAeval_3 ρ i) = eval z (ρ i) := by
  conv_rhs => rw [as_sum (ρ i)]
  rw [supportIdentity_60, map_sum, map_sum, ← Finset.sum_coe_sort (ρ i).support]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, aeval_monomial, map_one, one_mul,
    elimEqCoeff_3, eval_monomial]

private theorem aevalEqEval_62 (ρ : ι → MvPolynomial τ F) (z : τ → F) (i : ι) (t : τ) :
    aeval (Sum.elim (supportInProof ρ) z) (pderiv (Sum.inr t) (existsMvPolynomialAeval_3 ρ i)) = eval z (pderiv t (ρ i)) := by
  conv_rhs => rw [as_sum (ρ i)]
  rw [supportIdentity_60, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_coe_sort (ρ i).support]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Derivation.leibniz, pderiv_X_of_ne Sum.inl_ne_inr, smul_zero, add_zero, smul_eq_mul,
    pderiv_rename Sum.inr_injective, map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, pderiv_monomial,
    pderiv_monomial, aeval_monomial, elimEqCoeff_3, eval_monomial]
  push_cast
  ring

theorem aevalIdentitySumSumType : MvPolynomialSupportCondition_7 := by
  intro ι τ F _ _ _ ρ z w i
  refine ⟨aevalIdentity_188 ρ z i, fun hw => ?_⟩
  rw [Fintype.sum_sum_type]
  simp only [hw, zero_mul, Finset.sum_const_zero, zero_add]
  exact Finset.sum_congr rfl fun t _ => by rw [aevalEqEval_62]

end Arithmetic.TangentFormHeights.PrimeCharPCondition
