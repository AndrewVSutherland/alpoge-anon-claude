module
public import P.ArithmeticVariants.ParameterDependence.MvPolynomialTotalDegreeCondition

@[expose] public section

namespace Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl.SizedImpl

open MvPolynomial

private lemma supportCoeffEqCoeff {σ : Type} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    supportCoeff_2 P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold supportCoeff_2
  refine Finset.sum_subset h ?_
  intro a _ ha
  rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]

theorem supportSubsetUnionLeft : MvPolynomialSupportCoeffCondition_2 := by
  intro σ P Q
  classical
  have hP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [supportCoeffEqCoeff (P + Q) (MvPolynomial.support_add),
    supportCoeffEqCoeff P hP, supportCoeffEqCoeff Q hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hsum : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
  rw [hsum]
  exact Int.natAbs_add_le _ _

end Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl.SizedImpl
