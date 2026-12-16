module
public import P.ArithmeticVariants.GrowthSteps.ArithmeticVariantsCondition6

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.CardNatAbsCondition
open MvPolynomial

theorem adjugatePderiv : MvPolynomialDerivationCondition_2 := by
  intro ι _ _ T ρ
  refine ⟨fun k => ∑ l, (matrixMvPolynomial_13 T ρ).adjugate l k • pderiv (l : ι), fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (matrixMvPolynomial_13 T ρ)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (matrixMvPolynomial_13 T ρ).adjugate l k • pderiv (l : ι)) (ρ j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  by_cases hkj : k = j
  · subst hkj
    simpa [matrixMvPolynomial_13, mul_comm] using h
  · simpa [matrixMvPolynomial_13, mul_comm, hkj, Ne.symm hkj] using h

end Arithmetic.Variants.LogDerivativeLemmas.CardNatAbsCondition
